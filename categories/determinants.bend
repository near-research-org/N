import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./vectors.bend as V
import ./matrices.bend as Mat

# ============================================================================
# Theory of N (`ToN`) — General n x n Determinants, Adjugates & Ribet-Cramer
# Cancellation (`categories/determinants.bend`)
#
# Built on `rationals.bend`, `polynomials.bend`, `naturals.bend`,
# `vectors.bend`, and `matrices.bend` in 100% pure, terminating, constructive
# Bend 2:
#   1. Matrix algebra foundations (extensionality, entrywise product,
#      associativity, transpose-product, identity laws, scalar/minor ops).
#   2. General `n x n` determinant `mat_det` (Row-0 Laplace expansion with
#      `mat_minor`), congruence `mat_det_congr`, and `mat_det_id`.
#   3. Multilinear alternating laws: zero row, row scaling, full scaling,
#      row swap, duplicate rows, row-multiple addition,
#      `det(A * B) = det(A) * det(B)`, and `det(A^T) = det(A)`.
#   4. Classical adjugate `mat_adj`, `A * adj(A) = det(A) * I`,
#      `adj(A) * A = det(A) * I`, denominator-free `ribet_cramer_left`, and
#      `det(adj(A)) = det(A)^(n-1)`.
#   5. Concrete non-vacuity checks (2x2 and 3x3 determinant/adjugate/Cramer
#      witnesses).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Rational Helpers, Natural Arithmetic & Matrix Extensionality
# ----------------------------------------------------------------------------

def alt_sign(+k: Nat) -> B.Q:
  match k:
    case 0n: B.Q.one()
    case 1n+k1: B.Q.neg(alt_sign(k1))

def alt_sign_add(+a: Nat, +b: Nat) -> B.Q.eq(alt_sign(Nat.add(a, b)), B.Q.mul(alt_sign(a), alt_sign(b))):
  match a:
    case 0n: B.Q.eq_sym(B.Q.mul(B.Q.one(), alt_sign(b)), alt_sign(b), B.Q.mul_one_l(alt_sign(b)))
    case 1n+a1:
      B.Q.eq_trans(
        B.Q.neg(alt_sign(Nat.add(a1, b))),
        B.Q.neg(B.Q.mul(alt_sign(a1), alt_sign(b))),
        B.Q.mul(B.Q.neg(alt_sign(a1)), alt_sign(b)),
        B.Q.neg_congr(alt_sign(Nat.add(a1, b)), B.Q.mul(alt_sign(a1), alt_sign(b)), alt_sign_add(a1, b)),
        B.Q.eq_sym(B.Q.mul(B.Q.neg(alt_sign(a1)), alt_sign(b)), B.Q.neg(B.Q.mul(alt_sign(a1), alt_sign(b))),
          B.Q.mul_neg_l(alt_sign(a1), alt_sign(b))))

def alt_sign_sq(+k: Nat) -> B.Q.eq(B.Q.mul(alt_sign(k), alt_sign(k)), B.Q.one()):
  match k:
    case 0n: B.Q.mul_one_l(B.Q.one())
    case 1n+k1:
      B.Q.eq_trans(
        B.Q.mul(B.Q.neg(alt_sign(k1)), B.Q.neg(alt_sign(k1))),
        B.Q.mul(alt_sign(k1), alt_sign(k1)),
        B.Q.one(),
        B.Q.mul_neg_neg(alt_sign(k1), alt_sign(k1)),
        alt_sign_sq(k1))

def alt_sign_comm(+a: Nat, +b: Nat) -> {alt_sign(Nat.add(a, b)) == alt_sign(Nat.add(b, a)) : B.Q}:
  Equal.cong(Nat, B.Q, t => alt_sign(t), Nat.add(a, b), Nat.add(b, a), N.nat_add_comm(a, b))

# Constructive rational inverse for any nonzero rational `a` (from `a^2 > 0`).
def q_inv_ex.unpack(+a: B.Q, w: B.PEx<&2, &2, B.PosQ, p => B.Q.eq(B.Q.of_posq(p), B.Q.sq(a))>) ->
  B.PEx<&2, &2, B.Q, inv => B.Q.eq(B.Q.mul(a, inv), B.Q.one())>:
  match w:
    case B.ExIntro{+p, +hp}:
      +inv = B.Q.mul(a, B.Q.inv_posq(p))
      B.ExIntro{inv,
        B.Q.eq_trans(
          B.Q.mul(a, B.Q.mul(a, B.Q.inv_posq(p))),
          B.Q.mul(B.Q.sq(a), B.Q.inv_posq(p)),
          B.Q.one(),
          B.Q.eq_sym(B.Q.mul(B.Q.sq(a), B.Q.inv_posq(p)), B.Q.mul(a, B.Q.mul(a, B.Q.inv_posq(p))),
            B.Q.mul_assoc(a, a, B.Q.inv_posq(p))),
          B.Q.eq_trans(
            B.Q.mul(B.Q.sq(a), B.Q.inv_posq(p)),
            B.Q.mul(B.Q.of_posq(p), B.Q.inv_posq(p)),
            B.Q.one(),
            B.Q.mul_congr(B.Q.sq(a), B.Q.of_posq(p), B.Q.inv_posq(p), B.Q.inv_posq(p),
              B.Q.eq_sym(B.Q.of_posq(p), B.Q.sq(a), hp), B.Q.eq_refl(B.Q.inv_posq(p))),
            B.Q.mul_inv_posq(p)))}

def q_inv_ex(+a: B.Q, hnz: V.QNonZero(a)) -> B.PEx<&2, &2, B.Q, inv => B.Q.eq(B.Q.mul(a, inv), B.Q.one())>:
  q_inv_ex.unpack(a, B.Q.pos_of_qpos(B.Q.sq(a), hnz))

def q_mul_cancel_l(+a: B.Q, +x: B.Q, +y: B.Q, +hnz: V.QNonZero(a), +h: B.Q.eq(B.Q.mul(a, x), B.Q.mul(a, y))) ->
  B.Q.eq(x, y):
  +hsub = B.Q.eq_trans(
    B.Q.mul(a, B.Q.sub(x, y)),
    B.Q.sub(B.Q.mul(a, x), B.Q.mul(a, y)),
    B.Q.zero(),
    B.Q.mul_sub(a, x, y),
    B.Q.sub_eq_zero_of_eq(B.Q.mul(a, x), B.Q.mul(a, y), h))
  B.Q.eq_of_sub_zero(x, y, V.q_nonzero_mul_zero_r(a, B.Q.sub(x, y), hnz, hsub))

def q_eq_of_neg_eq(+a: B.Q, +b: B.Q, +h: B.Q.eq(B.Q.neg(a), B.Q.neg(b))) -> B.Q.eq(a, b):
  B.Q.eq_trans(a, B.Q.neg(B.Q.neg(a)), b,
    B.Q.eq_sym(B.Q.neg(B.Q.neg(a)), a, B.Q.neg_neg(a)),
    B.Q.eq_trans(B.Q.neg(B.Q.neg(a)), B.Q.neg(B.Q.neg(b)), b,
      B.Q.neg_congr(B.Q.neg(a), B.Q.neg(b), h), B.Q.neg_neg(b)))

def q_pow_congr(+x: B.Q, +y: B.Q, +k: Nat, +h: B.Q.eq(x, y)) -> B.Q.eq(Mat.q_pow(x, k), Mat.q_pow(y, k)):
  match k:
    case 0n: B.Q.eq_refl(B.Q.one())
    case 1n+k1: B.Q.mul_congr(x, y, Mat.q_pow(x, k1), Mat.q_pow(y, k1), h, q_pow_congr(x, y, k1, h))

def q_pow_one(+k: Nat) -> B.Q.eq(Mat.q_pow(B.Q.one(), k), B.Q.one()):
  match k:
    case 0n: B.Q.eq_refl(B.Q.one())
    case 1n+k1:
      B.Q.eq_trans(B.Q.mul(B.Q.one(), Mat.q_pow(B.Q.one(), k1)), Mat.q_pow(B.Q.one(), k1), B.Q.one(),
        B.Q.mul_one_l(Mat.q_pow(B.Q.one(), k1)), q_pow_one(k1))

def q_pow_mul(+a: B.Q, +b: B.Q, +k: Nat) -> B.Q.eq(Mat.q_pow(B.Q.mul(a, b), k), B.Q.mul(Mat.q_pow(a, k), Mat.q_pow(b, k))):
  match k:
    case 0n: B.Q.eq_sym(B.Q.mul(B.Q.one(), B.Q.one()), B.Q.one(), B.Q.mul_one_l(B.Q.one()))
    case 1n+k1:
      +pa = Mat.q_pow(a, k1)
      +pb = Mat.q_pow(b, k1)
      +env = {Con{a, Con{b, Con{pa, Con{pb, Nil{}}}}} : R.QEnv()}
      +hre = R.Ring.q_eq(env,
        R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{2}, R.QV{3}}},
        R.QMul{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{1}, R.QV{3}}}, {==})
      B.Q.eq_trans(
        B.Q.mul(B.Q.mul(a, b), Mat.q_pow(B.Q.mul(a, b), k1)),
        B.Q.mul(B.Q.mul(a, b), B.Q.mul(pa, pb)),
        B.Q.mul(B.Q.mul(a, pa), B.Q.mul(b, pb)),
        B.Q.mul_congr_r(B.Q.mul(a, b), Mat.q_pow(B.Q.mul(a, b), k1), B.Q.mul(pa, pb), q_pow_mul(a, b, k1)),
        hre)

def q_pow_zero_succ(+k: Nat) -> B.Q.eq(Mat.q_pow(B.Q.zero(), 1n+k), B.Q.zero()):
  B.Q.mul_zero_l(Mat.q_pow(B.Q.zero(), k))

def q_eq_of_eq(+x: B.Q, +y: B.Q, h: {x == y : B.Q}) -> B.Q.eq(x, y):
  %h : B.Q.eq(x, _)
  B.Q.eq_refl(x)

def nat_eq_dec.step(+a1: Nat, +b1: Nat,
  d: B.POr<&2, &0, {a1 == b1 : Nat}, B.Not({a1 == b1 : Nat})>) ->
  B.POr<&2, &0, {1n+a1 == 1n+b1 : Nat}, B.Not({1n+a1 == 1n+b1 : Nat})>:
  match d:
    case B.OrL{he}: B.OrL{Equal.cong(Nat, Nat, t => 1n+t, a1, b1, he)}
    case B.OrR{hne}: B.OrR{h => hne(N.nat_succ_inj(a1, b1, h))}

def nat_eq_dec(+a: Nat, +b: Nat) -> B.POr<&2, &0, {a == b : Nat}, B.Not({a == b : Nat})>:
  match a b:
    case 0n 0n: B.OrL{{==}}
    case 0n 1n+b1: B.OrR{h => N.nat_zero_ne_succ(b1, h)}
    case 1n+a1 0n: B.OrR{h => N.nat_succ_ne_zero(a1, h)}
    case 1n+a1 1n+b1: nat_eq_dec.step(a1, b1, nat_eq_dec(a1, b1))

def nat_lt_zero(+n: Nat, h: N.NatLt(n, 0n)) -> Empty:
  match h:
    case B.ExIntro{+k, hk}: N.nat_succ_ne_zero(Nat.add(n, k), hk)

def nat_lt_succ_self(+n: Nat) -> N.NatLt(n, 1n+n):
  B.ExIntro{0n, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(n, 0n), n, N.nat_add_zero_r(n))}

def nat_lt_zero_succ(+n: Nat) -> N.NatLt(0n, 1n+n):
  B.ExIntro{n, {==}}

def nat_lt_succ_mono(+a: Nat, +b: Nat, h: N.NatLt(a, b)) -> N.NatLt(1n+a, 1n+b):
  match h:
    case B.ExIntro{+k, hk}: B.ExIntro{k, Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(a, k), b, hk)}

def nat_lt_of_add_succ_le(+start: Nat, +m: Nat, +hi: Nat, h: N.NatLe(Nat.add(start, 1n+m), hi)) -> N.NatLt(start, hi):
  match h:
    case B.ExIntro{+d, hd}:
      B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), hi,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(1n+Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)}

def nat_le_shift_succ(+start: Nat, +m: Nat, +hi: Nat, h: N.NatLe(Nat.add(start, 1n+m), hi)) -> N.NatLe(Nat.add(1n+start, m), hi):
  match h:
    case B.ExIntro{+d, hd}:
      B.ExIntro{d,
        Equal.trans(Nat, Nat.add(1n+Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d), hi,
          Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
            Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)}

# --- Bounded Sum Congruence & Zero Helpers ---

def qsum_from_eq_lt(~E: Data, ~n_of: @+e: E -> Nat,
  ~f: @+e: E -> @+t: Nat -> B.Q, ~g: @+e: E -> @+t: Nat -> B.Q,
  ~heq: @+e: E -> @+t: Nat -> N.NatLt(t, n_of(e)) -> B.Q.eq(f(e, t), g(e, t)),
  +e: E, +len: Nat, +start: Nat, hhi: N.NatLe(Nat.add(start, len), n_of(e))) ->
  B.Q.eq(V.qsum_from(~E, ~f, e, len, start), V.qsum_from(~E, ~g, e, len, start)):
  match len hhi:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m +hhi1:
      B.Q.add_congr(f(e, start), g(e, start),
        V.qsum_from(~E, ~f, e, m, 1n+start), V.qsum_from(~E, ~g, e, m, 1n+start),
        heq(e, start, nat_lt_of_add_succ_le(start, m, n_of(e), hhi1)),
        qsum_from_eq_lt(~E, ~n_of, ~f, ~g, ~heq, e, m, 1n+start, nat_le_shift_succ(start, m, n_of(e), hhi1)))

def qsum_eq_lt(~E: Data, ~n_of: @+e: E -> Nat,
  ~f: @+e: E -> @+t: Nat -> B.Q, ~g: @+e: E -> @+t: Nat -> B.Q,
  ~heq: @+e: E -> @+t: Nat -> N.NatLt(t, n_of(e)) -> B.Q.eq(f(e, t), g(e, t)),
  +e: E) ->
  B.Q.eq(V.qsum(~E, ~f, e, n_of(e)), V.qsum(~E, ~g, e, n_of(e))):
  qsum_from_eq_lt(~E, ~n_of, ~f, ~g, ~heq, e, n_of(e), 0n, N.nat_le_refl(n_of(e)))

def qsum_from_zero_lt(~E: Data, ~n_of: @+e: E -> Nat,
  ~f: @+e: E -> @+t: Nat -> B.Q,
  ~hz: @+e: E -> @+t: Nat -> N.NatLt(t, n_of(e)) -> B.Q.eq(f(e, t), B.Q.zero()),
  +e: E, +len: Nat, +start: Nat, hhi: N.NatLe(Nat.add(start, len), n_of(e))) ->
  B.Q.eq(V.qsum_from(~E, ~f, e, len, start), B.Q.zero()):
  match len hhi:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m +hhi1:
      B.Q.eq_trans(
        B.Q.add(f(e, start), V.qsum_from(~E, ~f, e, m, 1n+start)),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(f(e, start), B.Q.zero(), V.qsum_from(~E, ~f, e, m, 1n+start), B.Q.zero(),
          hz(e, start, nat_lt_of_add_succ_le(start, m, n_of(e), hhi1)),
          qsum_from_zero_lt(~E, ~n_of, ~f, ~hz, e, m, 1n+start, nat_le_shift_succ(start, m, n_of(e), hhi1))),
        B.Q.add_zero_r(B.Q.zero()))

# --- Matrix Dimensions, Row Access, Drop & Extensionality ---

def mat_rows(M: V.QMat()) -> Nat:
  V.list_len(V.QVec(), M)

def mat_cols(M: V.QMat()) -> Nat:
  match M:
    case Nil{}: 0n
    case Con{row, _}: V.qvec_len(row)

def mat_shape_rows(+r: Nat, +c: Nat, +M: V.QMat(), h: Mat.mat_shape(r, c, M)) -> {mat_rows(M) == r : Nat}:
  B.PAnd.fst(&2, &2, {V.list_len(V.QVec(), M) == r : Nat}, V.AllLen(c, M), h)

def mat_shape_all_len(+r: Nat, +c: Nat, +M: V.QMat(), h: Mat.mat_shape(r, c, M)) -> V.AllLen(c, M):
  B.PAnd.snd(&2, &2, {V.list_len(V.QVec(), M) == r : Nat}, V.AllLen(c, M), h)

def mat_row(M: V.QMat(), i: Nat) -> V.QVec():
  match M i:
    case Nil{} _: Nil{}
    case Con{row, _} 0n: row
    case Con{_, rest} 1n+i1: mat_row(rest, i1)

def mat_at_eq_row_at(+M: V.QMat(), +i: Nat, +j: Nat) -> {Mat.mat_at(M, i, j) == V.qvec_at(mat_row(M, i), j) : B.Q}:
  match M i:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{_, rest} 1n+i1: mat_at_eq_row_at(rest, i1, j)

def mat_row_len(+r: Nat, +c: Nat, +M: V.QMat(), h: Mat.mat_shape(r, c, M), +i: Nat, hi: N.NatLt(i, r)) ->
  {V.qvec_len(mat_row(M, i)) == c : Nat}:
  match r M h i hi:
    case 0n _ _ _ hi0: B.Empty.elim({V.qvec_len(mat_row(M, i)) == c : Nat}, nat_lt_zero(i, hi0))
    case 1n+r1 Nil{} B.AndIntro{h0, _} _ _: B.Empty.elim({0n == c : Nat}, N.nat_zero_ne_succ(r1, h0))
    case 1n+_ Con{_, _} B.AndIntro{_, B.AndIntro{hrow, _}} 0n _: hrow
    case 1n+r1 Con{_, rest} B.AndIntro{hl, B.AndIntro{_, hrest}} 1n+i1 hi1:
      mat_row_len(r1, c, rest, B.AndIntro{N.nat_succ_inj(mat_rows(rest), r1, hl), hrest}, i1, V.nat_lt_succ_inj(i1, r1, hi1))

def mat_eq_rows(+A: V.QMat(), +B: V.QMat(), h: Mat.mat_eq(A, B)) -> {mat_rows(A) == mat_rows(B) : Nat}:
  match A B h:
    case Nil{} Nil{} _: {==}
    case Nil{} Con{_, bt} e: B.Empty.elim({0n == 1n+mat_rows(bt) : Nat}, e)
    case Con{_, at} Nil{} e: B.Empty.elim({1n+mat_rows(at) == 0n : Nat}, e)
    case Con{_, at} Con{_, bt} B.AndIntro{_, ht}:
      Equal.cong(Nat, Nat, t => 1n+t, mat_rows(at), mat_rows(bt), mat_eq_rows(at, bt, ht))

def qvec_drop(+k: Nat, v: V.QVec()) -> V.QVec():
  match k v:
    case 0n _: v
    case 1n+_ Nil{}: Nil{}
    case 1n+k1 Con{_, xs}: qvec_drop(k1, xs)

def qvec_head_drop(+k: Nat, +v: V.QVec()) -> {V.qvec_head(qvec_drop(k, v)) == V.qvec_at(v, k) : B.Q}:
  match k v:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+k1 Con{_, xs}: qvec_head_drop(k1, xs)

def qvec_tail_drop(+k: Nat, +v: V.QVec()) -> {V.qvec_tail(qvec_drop(k, v)) == qvec_drop(1n+k, v) : V.QVec()}:
  match k v:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+k1 Con{_, xs}: qvec_tail_drop(k1, xs)

def qvec_eq_of_at.head(+v0: V.QVec(), +k: Nat, +x: B.Q, +xs: V.QVec(),
  e: {Con{x, xs} == qvec_drop(k, v0) : V.QVec()}) -> {x == V.qvec_at(v0, k) : B.Q}:
  Equal.trans(B.Q, x, V.qvec_head(qvec_drop(k, v0)), V.qvec_at(v0, k),
    Equal.cong(V.QVec(), B.Q, t => V.qvec_head(t), Con{x, xs}, qvec_drop(k, v0), e),
    qvec_head_drop(k, v0))

def qvec_eq_of_at.tail(+v0: V.QVec(), +k: Nat, +x: B.Q, +xs: V.QVec(),
  e: {Con{x, xs} == qvec_drop(k, v0) : V.QVec()}) -> {xs == qvec_drop(1n+k, v0) : V.QVec()}:
  Equal.trans(V.QVec(), xs, V.qvec_tail(qvec_drop(k, v0)), qvec_drop(1n+k, v0),
    Equal.cong(V.QVec(), V.QVec(), t => V.qvec_tail(t), Con{x, xs}, qvec_drop(k, v0), e),
    qvec_tail_drop(k, v0))

def qvec_eq_of_at_from(~E: Data, ~c_of: @+e: E -> Nat,
  ~u_of: @+e: E -> V.QVec(), ~v_of: @+e: E -> V.QVec(),
  ~hall: @+e: E -> @+j: Nat -> N.NatLt(j, c_of(e)) -> B.Q.eq(V.qvec_at(u_of(e), j), V.qvec_at(v_of(e), j)),
  +e: E, +rem: Nat, +k: Nat, +u: V.QVec(), +v: V.QVec(),
  +eu: {u == qvec_drop(k, u_of(e)) : V.QVec()}, +ev: {v == qvec_drop(k, v_of(e)) : V.QVec()},
  +hk: N.NatLe(Nat.add(k, rem), c_of(e)),
  hu: {V.qvec_len(u) == rem : Nat}, hv: {V.qvec_len(v) == rem : Nat}) -> V.qvec_eq(u, v):
  match rem u v hu hv:
    case 0n Nil{} Nil{} _ _: Unit{}
    case 0n Con{_, xs} _ h0 _: B.Empty.elim(V.qvec_eq(u, v), N.nat_succ_ne_zero(V.qvec_len(xs), h0))
    case 0n _ Con{_, ys} _ h0: B.Empty.elim(V.qvec_eq(u, v), N.nat_succ_ne_zero(V.qvec_len(ys), h0))
    case 1n+r1 Nil{} _ h0 _: B.Empty.elim(V.qvec_eq(Nil{}, v), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 _ Nil{} _ h0: B.Empty.elim(V.qvec_eq(u, Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+x, +xs} Con{+y, +ys} hu1 hv1:
      +hx = q_eq_of_eq(x, V.qvec_at(u_of(e), k), qvec_eq_of_at.head(u_of(e), k, x, xs, eu))
      +hy = q_eq_of_eq(y, V.qvec_at(v_of(e), k), qvec_eq_of_at.head(v_of(e), k, y, ys, ev))
      +hxy = B.Q.eq_trans(x, V.qvec_at(u_of(e), k), y, hx,
        B.Q.eq_trans(V.qvec_at(u_of(e), k), V.qvec_at(v_of(e), k), y,
          hall(e, k, nat_lt_of_add_succ_le(k, r1, c_of(e), hk)),
          B.Q.eq_sym(y, V.qvec_at(v_of(e), k), hy)))
      B.AndIntro{hxy,
        qvec_eq_of_at_from(~E, ~c_of, ~u_of, ~v_of, ~hall, e, r1, 1n+k, xs, ys,
          qvec_eq_of_at.tail(u_of(e), k, x, xs, eu),
          qvec_eq_of_at.tail(v_of(e), k, y, ys, ev),
          nat_le_shift_succ(k, r1, c_of(e), hk),
          N.nat_succ_inj(V.qvec_len(xs), r1, hu1),
          N.nat_succ_inj(V.qvec_len(ys), r1, hv1))}

def qvec_eq_of_at_lt(~E: Data, ~c_of: @+e: E -> Nat,
  ~u_of: @+e: E -> V.QVec(), ~v_of: @+e: E -> V.QVec(),
  ~hall: @+e: E -> @+j: Nat -> N.NatLt(j, c_of(e)) -> B.Q.eq(V.qvec_at(u_of(e), j), V.qvec_at(v_of(e), j)),
  +e: E, hu: {V.qvec_len(u_of(e)) == c_of(e) : Nat}, hv: {V.qvec_len(v_of(e)) == c_of(e) : Nat}) ->
  V.qvec_eq(u_of(e), v_of(e)):
  qvec_eq_of_at_from(~E, ~c_of, ~u_of, ~v_of, ~hall, e, c_of(e), 0n, u_of(e), v_of(e),
    {==}, {==}, N.nat_le_refl(c_of(e)), hu, hv)

def mat_drop(+k: Nat, M: V.QMat()) -> V.QMat():
  match k M:
    case 0n _: M
    case 1n+_ Nil{}: Nil{}
    case 1n+k1 Con{_, rest}: mat_drop(k1, rest)

def mat_head_row(M: V.QMat()) -> V.QVec():
  match M:
    case Nil{}: Nil{}
    case Con{row, _}: row

def mat_tail_rows(M: V.QMat()) -> V.QMat():
  match M:
    case Nil{}: Nil{}
    case Con{_, rest}: rest

def mat_head_drop(+k: Nat, +M: V.QMat()) -> {mat_head_row(mat_drop(k, M)) == mat_row(M, k) : V.QVec()}:
  match k M:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+k1 Con{_, rest}: mat_head_drop(k1, rest)

def mat_tail_drop(+k: Nat, +M: V.QMat()) -> {mat_tail_rows(mat_drop(k, M)) == mat_drop(1n+k, M) : V.QMat()}:
  match k M:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+k1 Con{_, rest}: mat_tail_drop(k1, rest)

def mat_eq_of_at.head_row(+M0: V.QMat(), +k: Nat, +row: V.QVec(), +rest: V.QMat(),
  e: {Con{row, rest} == mat_drop(k, M0) : V.QMat()}) -> {row == mat_row(M0, k) : V.QVec()}:
  Equal.trans(V.QVec(), row, mat_head_row(mat_drop(k, M0)), mat_row(M0, k),
    Equal.cong(V.QMat(), V.QVec(), t => mat_head_row(t), Con{row, rest}, mat_drop(k, M0), e),
    mat_head_drop(k, M0))

def mat_eq_of_at.tail_rows(+M0: V.QMat(), +k: Nat, +row: V.QVec(), +rest: V.QMat(),
  e: {Con{row, rest} == mat_drop(k, M0) : V.QMat()}) -> {rest == mat_drop(1n+k, M0) : V.QMat()}:
  Equal.trans(V.QMat(), rest, mat_tail_rows(mat_drop(k, M0)), mat_drop(1n+k, M0),
    Equal.cong(V.QMat(), V.QMat(), t => mat_tail_rows(t), Con{row, rest}, mat_drop(k, M0), e),
    mat_tail_drop(k, M0))

type RowEqEnv<-E: Data, -r_of: @+e: E -> Nat> is Data:
  MkRowEqEnv{e: E, k: Nat, hk: N.NatLt(k, r_of(e))}

def RowEqEnv.e(-E: Data, -r_of: @+e: E -> Nat, re: RowEqEnv<E, r_of>) -> E:
  match re:
    case MkRowEqEnv{e0, _, _}: e0

def RowEqEnv.k(-E: Data, -r_of: @+e: E -> Nat, re: RowEqEnv<E, r_of>) -> Nat:
  match re:
    case MkRowEqEnv{_, k0, _}: k0

def RowEqEnv.hk(-E: Data, -r_of: @+e: E -> Nat, +re: RowEqEnv<E, r_of>) ->
  N.NatLt(RowEqEnv.k(E, r_of, re), r_of(RowEqEnv.e(E, r_of, re))):
  match re:
    case MkRowEqEnv{_, _, hk0}: hk0

def mat_eq_of_at_from.pt(~E: Data, ~r_of: @+e: E -> Nat, ~c_of: @+e: E -> Nat,
  ~A_of: @+e: E -> V.QMat(), ~B_of: @+e: E -> V.QMat(),
  ~hall: @+e: E -> @+i: Nat -> @+j: Nat -> N.NatLt(i, r_of(e)) -> N.NatLt(j, c_of(e)) ->
         B.Q.eq(Mat.mat_at(A_of(e), i, j), Mat.mat_at(B_of(e), i, j)),
  +re: RowEqEnv<E, r_of>, +j: Nat, hj: N.NatLt(j, c_of(RowEqEnv.e(E, r_of, re)))) ->
  B.Q.eq(V.qvec_at(mat_row(A_of(RowEqEnv.e(E, r_of, re)), RowEqEnv.k(E, r_of, re)), j),
         V.qvec_at(mat_row(B_of(RowEqEnv.e(E, r_of, re)), RowEqEnv.k(E, r_of, re)), j)):
  match re hj:
    case MkRowEqEnv{+e0, +k0, hk0} hj0:
      B.Q.eq_trans(V.qvec_at(mat_row(A_of(e0), k0), j), Mat.mat_at(A_of(e0), k0, j), V.qvec_at(mat_row(B_of(e0), k0), j),
        q_eq_of_eq(V.qvec_at(mat_row(A_of(e0), k0), j), Mat.mat_at(A_of(e0), k0, j),
          Equal.sym(B.Q, Mat.mat_at(A_of(e0), k0, j), V.qvec_at(mat_row(A_of(e0), k0), j), mat_at_eq_row_at(A_of(e0), k0, j))),
        B.Q.eq_trans(Mat.mat_at(A_of(e0), k0, j), Mat.mat_at(B_of(e0), k0, j), V.qvec_at(mat_row(B_of(e0), k0), j),
          hall(e0, k0, j, hk0, hj0),
          q_eq_of_eq(Mat.mat_at(B_of(e0), k0, j), V.qvec_at(mat_row(B_of(e0), k0), j), mat_at_eq_row_at(B_of(e0), k0, j))))

def mat_eq_of_at_from(~E: Data, ~r_of: @+e: E -> Nat, ~c_of: @+e: E -> Nat,
  ~A_of: @+e: E -> V.QMat(), ~B_of: @+e: E -> V.QMat(),
  ~hall: @+e: E -> @+i: Nat -> @+j: Nat -> N.NatLt(i, r_of(e)) -> N.NatLt(j, c_of(e)) ->
         B.Q.eq(Mat.mat_at(A_of(e), i, j), Mat.mat_at(B_of(e), i, j)),
  +e: E, +rem: Nat, +k: Nat, +A: V.QMat(), +B: V.QMat(),
  +ea: {A == mat_drop(k, A_of(e)) : V.QMat()}, +eb: {B == mat_drop(k, B_of(e)) : V.QMat()},
  +hk: N.NatLe(Nat.add(k, rem), r_of(e)),
  ha: Mat.mat_shape(rem, c_of(e), A), hb: Mat.mat_shape(rem, c_of(e), B)) -> Mat.mat_eq(A, B):
  match rem A B ha hb:
    case 0n Nil{} Nil{} _ _: Unit{}
    case 0n Con{_, ta} _ B.AndIntro{h0, _} _: B.Empty.elim(Mat.mat_eq(A, B), N.nat_succ_ne_zero(mat_rows(ta), h0))
    case 0n _ Con{_, tb} _ B.AndIntro{h0, _}: B.Empty.elim(Mat.mat_eq(A, B), N.nat_succ_ne_zero(mat_rows(tb), h0))
    case 1n+r1 Nil{} _ B.AndIntro{h0, _} _: B.Empty.elim(Mat.mat_eq(Nil{}, B), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 _ Nil{} _ B.AndIntro{h0, _}: B.Empty.elim(Mat.mat_eq(A, Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+ra, +ta} Con{+rb, +tb} B.AndIntro{hla, B.AndIntro{+hra, hta}} B.AndIntro{hlb, B.AndIntro{+hrb, htb}}:
      +hra_eq = mat_eq_of_at.head_row(A_of(e), k, ra, ta, ea)
      +hrb_eq = mat_eq_of_at.head_row(B_of(e), k, rb, tb, eb)
      +hk_lt = nat_lt_of_add_succ_le(k, r1, r_of(e), hk)
      +hrow_len_a = Equal.trans(Nat, V.qvec_len(mat_row(A_of(e), k)), V.qvec_len(ra), c_of(e),
        Equal.cong(V.QVec(), Nat, t => V.qvec_len(t), mat_row(A_of(e), k), ra,
          Equal.sym(V.QVec(), ra, mat_row(A_of(e), k), hra_eq)), hra)
      +hrow_len_b = Equal.trans(Nat, V.qvec_len(mat_row(B_of(e), k)), V.qvec_len(rb), c_of(e),
        Equal.cong(V.QVec(), Nat, t => V.qvec_len(t), mat_row(B_of(e), k), rb,
          Equal.sym(V.QVec(), rb, mat_row(B_of(e), k), hrb_eq)), hrb)
      +hrow_eq0 = qvec_eq_of_at_lt(
        ~RowEqEnv<E, r_of>,
        ~(+re => c_of(RowEqEnv.e(E, r_of, re))),
        ~(+re => mat_row(A_of(RowEqEnv.e(E, r_of, re)), RowEqEnv.k(E, r_of, re))),
        ~(+re => mat_row(B_of(RowEqEnv.e(E, r_of, re)), RowEqEnv.k(E, r_of, re))),
        ~(+re => +j => hj => mat_eq_of_at_from.pt(~E, ~r_of, ~c_of, ~A_of, ~B_of, ~hall, re, j, hj)),
        MkRowEqEnv{e, k, hk_lt}, hrow_len_a, hrow_len_b)
      +hrow_eq = V.qvec_eq_trans(ra, mat_row(A_of(e), k), rb,
        V.qvec_eq_of_eq(ra, mat_row(A_of(e), k), hra_eq),
        V.qvec_eq_trans(mat_row(A_of(e), k), mat_row(B_of(e), k), rb,
          hrow_eq0, V.qvec_eq_of_eq(mat_row(B_of(e), k), rb, Equal.sym(V.QVec(), rb, mat_row(B_of(e), k), hrb_eq))))
      B.AndIntro{hrow_eq,
        mat_eq_of_at_from(~E, ~r_of, ~c_of, ~A_of, ~B_of, ~hall, e, r1, 1n+k, ta, tb,
          mat_eq_of_at.tail_rows(A_of(e), k, ra, ta, ea),
          mat_eq_of_at.tail_rows(B_of(e), k, rb, tb, eb),
          nat_le_shift_succ(k, r1, r_of(e), hk),
          B.AndIntro{N.nat_succ_inj(mat_rows(ta), r1, hla), hta},
          B.AndIntro{N.nat_succ_inj(mat_rows(tb), r1, hlb), htb})}

def mat_eq_of_at_lt(~E: Data, ~r_of: @+e: E -> Nat, ~c_of: @+e: E -> Nat,
  ~A_of: @+e: E -> V.QMat(), ~B_of: @+e: E -> V.QMat(),
  ~hall: @+e: E -> @+i: Nat -> @+j: Nat -> N.NatLt(i, r_of(e)) -> N.NatLt(j, c_of(e)) ->
         B.Q.eq(Mat.mat_at(A_of(e), i, j), Mat.mat_at(B_of(e), i, j)),
  +e: E, ha: Mat.mat_shape(r_of(e), c_of(e), A_of(e)), hb: Mat.mat_shape(r_of(e), c_of(e), B_of(e))) ->
  Mat.mat_eq(A_of(e), B_of(e)):
  mat_eq_of_at_from(~E, ~r_of, ~c_of, ~A_of, ~B_of, ~hall, e, r_of(e), 0n, A_of(e), B_of(e),
    {==}, {==}, N.nat_le_refl(r_of(e)), ha, hb)

# --- 2. General `n x n` Determinant (`mat_det`), Minor Helper, Congruence & Identity ---

def skip_idx(+k: Nat, +x: Nat) -> Nat:
  match k x:
    case 0n _: 1n+x
    case 1n+_ 0n: 0n
    case 1n+k1 1n+x1: 1n+skip_idx(k1, x1)

def qvec_drop_at(v: V.QVec(), +j: Nat) -> V.QVec():
  match v j:
    case Nil{} _: Nil{}
    case Con{_, xs} 0n: xs
    case Con{x, xs} 1n+j1: Con{x, qvec_drop_at(xs, j1)}

def mat_drop_row(M: V.QMat(), +i: Nat) -> V.QMat():
  match M i:
    case Nil{} _: Nil{}
    case Con{_, rest} 0n: rest
    case Con{row, rest} 1n+i1: Con{row, mat_drop_row(rest, i1)}

def mat_drop_col(M: V.QMat(), +j: Nat) -> V.QMat():
  match M:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{qvec_drop_at(row, j), mat_drop_col(rest, j)}

def mat_minor(M: V.QMat(), +i: Nat, +j: Nat) -> V.QMat():
  mat_drop_col(mat_drop_row(M, i), j)

def mat_det_go(+n: Nat, +rem: Nat, +j: Nat, +M: V.QMat()) -> B.Q:
  match n rem:
    case 0n _: B.Q.one()
    case 1n+_ 0n: B.Q.zero()
    case 1n+m 1n+r1:
      B.Q.add(
        B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(M, 0n, j), mat_det_go(m, m, 0n, mat_minor(M, 0n, j)))),
        mat_det_go(1n+m, r1, 1n+j, M))

def mat_det_n(+n: Nat, +M: V.QMat()) -> B.Q:
  mat_det_go(n, n, 0n, M)

def mat_det(+M: V.QMat()) -> B.Q:
  mat_det_n(mat_rows(M), M)

def mat_det_row0_term(+p: V.DPair<Nat, V.QMat()>, +j: Nat) -> B.Q:
  B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(V.DPair.snd(Nat, V.QMat(), p), 0n, j),
    mat_det_n(V.DPair.fst(Nat, V.QMat(), p), mat_minor(V.DPair.snd(Nat, V.QMat(), p), 0n, j))))

def mat_det_go_eq_qsum(+m: Nat, +rem: Nat, +j: Nat, +M: V.QMat()) ->
  {mat_det_go(1n+m, rem, j, M) == V.qsum_from(~V.DPair<Nat, V.QMat()>, ~mat_det_row0_term, V.MkDPair{m, M}, rem, j) : B.Q}:
  match rem:
    case 0n: {==}
    case 1n+r1:
      Equal.cong(B.Q, B.Q,
        t => B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(M, 0n, j), mat_det_n(m, mat_minor(M, 0n, j)))), t),
        mat_det_go(1n+m, r1, 1n+j, M),
        V.qsum_from(~V.DPair<Nat, V.QMat()>, ~mat_det_row0_term, V.MkDPair{m, M}, r1, 1n+j),
        mat_det_go_eq_qsum(m, r1, 1n+j, M))

def mat_det_n_eq_qsum(+m: Nat, +M: V.QMat()) ->
  {mat_det_n(1n+m, M) == V.qsum(~V.DPair<Nat, V.QMat()>, ~mat_det_row0_term, V.MkDPair{m, M}, 1n+m) : B.Q}:
  mat_det_go_eq_qsum(m, 1n+m, 0n, M)

# --- Matrix Scalar Multiplication & Product Laws ---

def mat_scale(+c: B.Q, M: V.QMat()) -> V.QMat():
  match M:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{V.qvec_scale(c, row), mat_scale(c, rest)}

def mat_scale_rows(+c: B.Q, +M: V.QMat()) -> {mat_rows(mat_scale(c, M)) == mat_rows(M) : Nat}:
  match M:
    case Nil{}: {==}
    case Con{_, rest}: Equal.cong(Nat, Nat, t => 1n+t, mat_rows(mat_scale(c, rest)), mat_rows(rest), mat_scale_rows(c, rest))

def all_len_scale(+cols: Nat, +c: B.Q, +M: V.QMat(), h: V.AllLen(cols, M)) -> V.AllLen(cols, mat_scale(c, M)):
  match M h:
    case Nil{} _: Unit{}
    case Con{+row, rest} B.AndIntro{hr, ht}:
      B.AndIntro{Equal.trans(Nat, V.qvec_len(V.qvec_scale(c, row)), V.qvec_len(row), cols, V.qvec_scale_len(c, row), hr),
        all_len_scale(cols, c, rest, ht)}

def mat_shape_scale(+r: Nat, +cols: Nat, +c: B.Q, +M: V.QMat(), h: Mat.mat_shape(r, cols, M)) ->
  Mat.mat_shape(r, cols, mat_scale(c, M)):
  match h:
    case B.AndIntro{hr, hc}:
      B.AndIntro{Equal.trans(Nat, mat_rows(mat_scale(c, M)), mat_rows(M), r, mat_scale_rows(c, M), hr),
        all_len_scale(cols, c, M, hc)}

def qvec_at_scale(+c: B.Q, +v: V.QVec(), +j: Nat) -> B.Q.eq(V.qvec_at(V.qvec_scale(c, v), j), B.Q.mul(c, V.qvec_at(v, j))):
  match v j:
    case Nil{} _: B.Q.eq_sym(B.Q.mul(c, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(c))
    case Con{+x, _} 0n: B.Q.eq_refl(B.Q.mul(c, x))
    case Con{_, xs} 1n+j1: qvec_at_scale(c, xs, j1)

def mat_at_scale(+c: B.Q, +M: V.QMat(), +i: Nat, +j: Nat) ->
  B.Q.eq(Mat.mat_at(mat_scale(c, M), i, j), B.Q.mul(c, Mat.mat_at(M, i, j))):
  match M i:
    case Nil{} _: B.Q.eq_sym(B.Q.mul(c, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(c))
    case Con{+row, _} 0n: qvec_at_scale(c, row, j)
    case Con{_, rest} 1n+i1: mat_at_scale(c, rest, i1, j)

def mat_scale_congr(+c1: B.Q, +c2: B.Q, +A: V.QMat(), +B: V.QMat(),
  +hc: B.Q.eq(c1, c2), h: Mat.mat_eq(A, B)) -> Mat.mat_eq(mat_scale(c1, A), mat_scale(c2, B)):
  match A B h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Mat.mat_eq(Nil{}, mat_scale(c2, B)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(Mat.mat_eq(mat_scale(c1, A), Nil{}), e)
    case Con{+r1, t1} Con{+r2, t2} B.AndIntro{hr, ht}:
      B.AndIntro{V.qvec_scale_congr(c1, c2, r1, r2, hc, hr), mat_scale_congr(c1, c2, t1, t2, hc, ht)}

def qvec_scale_one(+v: V.QVec()) -> V.qvec_eq(V.qvec_scale(B.Q.one(), v), v):
  match v:
    case Nil{}: Unit{}
    case Con{+x, xs}: B.AndIntro{B.Q.mul_one_l(x), qvec_scale_one(xs)}

def mat_scale_one(+M: V.QMat()) -> Mat.mat_eq(mat_scale(B.Q.one(), M), M):
  match M:
    case Nil{}: Unit{}
    case Con{+row, rest}: B.AndIntro{qvec_scale_one(row), mat_scale_one(rest)}

def mat_scale_scale(+a: B.Q, +b: B.Q, +M: V.QMat()) -> Mat.mat_eq(mat_scale(a, mat_scale(b, M)), mat_scale(B.Q.mul(a, b), M)):
  match M:
    case Nil{}: Unit{}
    case Con{+row, rest}:
      B.AndIntro{V.qvec_eq_sym(V.qvec_scale(B.Q.mul(a, b), row), V.qvec_scale(a, V.qvec_scale(b, row)), V.qvec_scale_mul(a, b, row)),
        mat_scale_scale(a, b, rest)}

def qdot_nil_r(+row: V.QVec()) -> B.Q.eq(V.qdot(row, Nil{}), B.Q.zero()):
  match row:
    case Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{_, _}: B.Q.eq_refl(B.Q.zero())

def qvec_at_mul_row(+row: V.QVec(), +Bt: V.QMat(), +j: Nat) ->
  B.Q.eq(V.qvec_at(Mat.mat_mul_row(row, Bt), j), V.qdot(row, mat_row(Bt, j))):
  match Bt j:
    case Nil{} _: B.Q.eq_sym(V.qdot(row, Nil{}), B.Q.zero(), qdot_nil_r(row))
    case Con{+col, _} 0n: B.Q.eq_refl(V.qdot(row, col))
    case Con{_, rest} 1n+j1: qvec_at_mul_row(row, rest, j1)

def mat_at_mul_t(+A: V.QMat(), +Bt: V.QMat(), +i: Nat, +j: Nat) ->
  B.Q.eq(Mat.mat_at(Mat.mat_mul_t(A, Bt), i, j), V.qdot(mat_row(A, i), mat_row(Bt, j))):
  match A i:
    case Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Con{+row, _} 0n: qvec_at_mul_row(row, Bt, j)
    case Con{_, rest} 1n+i1: mat_at_mul_t(rest, Bt, i1, j)

type MulEnv is Data:
  MkMulEnv{A: V.QMat(), B: V.QMat(), i: Nat, j: Nat}

def mul_term(+e: MulEnv, +t: Nat) -> B.Q:
  match e:
    case MkMulEnv{A, B, i, j}: B.Q.mul(Mat.mat_at(A, i, t), Mat.mat_at(B, t, j))

type MulQdotEnv is Data:
  MkMulQdotEnv{k: Nat, c: Nat, A: V.QMat(), B: V.QMat(), hcb: V.AllLen(c, B), i: Nat, j: Nat}

def mul_qdot_env_k(+e: MulQdotEnv) -> Nat:
  match e:
    case MkMulQdotEnv{k, _, _, _, _, _, _}: k

def mul_qdot_to_dpair(+e0: MulQdotEnv) -> V.DPair<V.QVec(), V.QVec()>:
  match e0:
    case MkMulQdotEnv{_, c0, A0, B0, _, i0, j0}: V.MkDPair{mat_row(A0, i0), mat_row(Mat.mat_transpose(c0, B0), j0)}

def mul_qdot_to_mul(+e0: MulQdotEnv) -> MulEnv:
  match e0:
    case MkMulQdotEnv{_, _, A0, B0, _, i0, j0}: MkMulEnv{A0, B0, i0, j0}

def mul_qdot_lhs(+e: MulQdotEnv, +t: Nat) -> B.Q:
  V.qdot_term(mul_qdot_to_dpair(e), t)

def mul_qdot_rhs(+e: MulQdotEnv, +t: Nat) -> B.Q:
  mul_term(mul_qdot_to_mul(e), t)

def mul_qdot_pt(+e: MulQdotEnv, +t: Nat, _: N.NatLt(t, mul_qdot_env_k(e))) ->
  B.Q.eq(mul_qdot_lhs(e, t), mul_qdot_rhs(e, t)):
  match e:
    case MkMulQdotEnv{_, c, A, B, hcb, i, j}:
      +Bt = Mat.mat_transpose(c, B)
      B.Q.mul_congr(
        V.qvec_at(mat_row(A, i), t), Mat.mat_at(A, i, t),
        V.qvec_at(mat_row(Bt, j), t), Mat.mat_at(B, t, j),
        q_eq_of_eq(V.qvec_at(mat_row(A, i), t), Mat.mat_at(A, i, t),
          Equal.sym(B.Q, Mat.mat_at(A, i, t), V.qvec_at(mat_row(A, i), t), mat_at_eq_row_at(A, i, t))),
        q_eq_of_eq(V.qvec_at(mat_row(Bt, j), t), Mat.mat_at(B, t, j),
          Equal.trans(B.Q, V.qvec_at(mat_row(Bt, j), t), Mat.mat_at(Bt, j, t), Mat.mat_at(B, t, j),
            Equal.sym(B.Q, Mat.mat_at(Bt, j, t), V.qvec_at(mat_row(Bt, j), t), mat_at_eq_row_at(Bt, j, t)),
            Mat.mat_at_transpose(c, B, hcb, j, t))))

def qsum_from_reindex(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+t: Nat -> B.Q, ~g: @+e: E2 -> @+t: Nat -> B.Q,
  ~phi: @+e: E1 -> E2, ~heq: @+e: E1 -> @+t: Nat -> B.Q.eq(f(e, t), g(phi(e), t)),
  +e: E1, +len: Nat, +start: Nat) ->
  B.Q.eq(V.qsum_from(~E1, ~f, e, len, start), V.qsum_from(~E2, ~g, phi(e), len, start)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      B.Q.add_congr(f(e, start), g(phi(e), start),
        V.qsum_from(~E1, ~f, e, m, 1n+start), V.qsum_from(~E2, ~g, phi(e), m, 1n+start),
        heq(e, start), qsum_from_reindex(~E1, ~E2, ~f, ~g, ~phi, ~heq, e, m, 1n+start))

def mat_at_mul_qsum_lt(+r: Nat, +k: Nat, +c: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: Mat.mat_shape(r, k, A), +hb: Mat.mat_shape(k, c, B),
  +i: Nat, +j: Nat, hi: N.NatLt(i, r), hj: N.NatLt(j, c)) ->
  B.Q.eq(Mat.mat_at(Mat.mat_mul(c, A, B), i, j), V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, B, i, j}, k)):
  +Bt = Mat.mat_transpose(c, B)
  +hbt = Mat.mat_shape_transpose(k, c, B, hb)
  +hri = mat_row_len(r, k, A, ha, i, hi)
  +hbj = mat_row_len(c, k, Bt, hbt, j, hj)
  +hcb = mat_shape_all_len(k, c, B, hb)
  +env = {MkMulQdotEnv{k, c, A, B, hcb, i, j} : MulQdotEnv}
  +h1 = mat_at_mul_t(A, Bt, i, j)
  +h2 = V.qdot_eq_qsum(k, mat_row(A, i), mat_row(Bt, j), hri, hbj)
  +h3 = B.Q.eq_sym(
    V.qsum(~MulQdotEnv, ~mul_qdot_lhs, env, k),
    V.qsum(~V.DPair<V.QVec(), V.QVec()>, ~V.qdot_term, V.MkDPair{mat_row(A, i), mat_row(Bt, j)}, k),
    qsum_from_reindex(~MulQdotEnv, ~V.DPair<V.QVec(), V.QVec()>, ~mul_qdot_lhs, ~V.qdot_term,
      ~mul_qdot_to_dpair, ~(+e0 => +t => B.Q.eq_refl(mul_qdot_lhs(e0, t))), env, k, 0n))
  +h4 = qsum_eq_lt(~MulQdotEnv, ~mul_qdot_env_k, ~mul_qdot_lhs, ~mul_qdot_rhs, ~mul_qdot_pt, env)
  +h5 = qsum_from_reindex(~MulQdotEnv, ~MulEnv, ~mul_qdot_rhs, ~mul_term,
    ~mul_qdot_to_mul, ~(+e0 => +t => B.Q.eq_refl(mul_qdot_rhs(e0, t))), env, k, 0n)
  B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(c, A, B), i, j), V.qdot(mat_row(A, i), mat_row(Bt, j)),
    V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, B, i, j}, k),
    h1,
    B.Q.eq_trans(V.qdot(mat_row(A, i), mat_row(Bt, j)),
      V.qsum(~V.DPair<V.QVec(), V.QVec()>, ~V.qdot_term, V.MkDPair{mat_row(A, i), mat_row(Bt, j)}, k),
      V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, B, i, j}, k), h2,
      B.Q.eq_trans(
        V.qsum(~V.DPair<V.QVec(), V.QVec()>, ~V.qdot_term, V.MkDPair{mat_row(A, i), mat_row(Bt, j)}, k),
        V.qsum(~MulQdotEnv, ~mul_qdot_lhs, env, k),
        V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, B, i, j}, k), h3,
        B.Q.eq_trans(
          V.qsum(~MulQdotEnv, ~mul_qdot_lhs, env, k),
          V.qsum(~MulQdotEnv, ~mul_qdot_rhs, env, k),
          V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, B, i, j}, k), h4, h5))))

# --- Transpose & Product Congruence, Associativity, Transpose-Product, Identity ---

type TransCongrEnv is Data:
  MkTransCongrEnv{r: Nat, c: Nat, A: V.QMat(), B: V.QMat(), ha: Mat.mat_shape(r, c, A), hb: Mat.mat_shape(r, c, B), hab: Mat.mat_eq(A, B)}

def TransCongrEnv.r(+e: TransCongrEnv) -> Nat:
  match e:
    case MkTransCongrEnv{r, _, _, _, _, _, _}: r

def TransCongrEnv.c(+e: TransCongrEnv) -> Nat:
  match e:
    case MkTransCongrEnv{_, c, _, _, _, _, _}: c

def TransCongrEnv.tA(+e: TransCongrEnv) -> V.QMat():
  match e:
    case MkTransCongrEnv{_, c, A, _, _, _, _}: Mat.mat_transpose(c, A)

def TransCongrEnv.tB(+e: TransCongrEnv) -> V.QMat():
  match e:
    case MkTransCongrEnv{_, c, _, B, _, _, _}: Mat.mat_transpose(c, B)

def mat_transpose_congr.entry(+e: TransCongrEnv, +i: Nat, +j: Nat,
  _: N.NatLt(i, TransCongrEnv.c(e)), _: N.NatLt(j, TransCongrEnv.r(e))) ->
  B.Q.eq(Mat.mat_at(TransCongrEnv.tA(e), i, j), Mat.mat_at(TransCongrEnv.tB(e), i, j)):
  match e:
    case MkTransCongrEnv{r, c, A, B, ha, hb, hab}:
      B.Q.eq_trans(
        Mat.mat_at(Mat.mat_transpose(c, A), i, j),
        Mat.mat_at(A, j, i),
        Mat.mat_at(Mat.mat_transpose(c, B), i, j),
        q_eq_of_eq(Mat.mat_at(Mat.mat_transpose(c, A), i, j), Mat.mat_at(A, j, i),
          Mat.mat_at_transpose(c, A, mat_shape_all_len(r, c, A, ha), i, j)),
        B.Q.eq_trans(Mat.mat_at(A, j, i), Mat.mat_at(B, j, i), Mat.mat_at(Mat.mat_transpose(c, B), i, j),
          Mat.mat_at_eq_of_eq(A, B, hab, j, i),
          q_eq_of_eq(Mat.mat_at(B, j, i), Mat.mat_at(Mat.mat_transpose(c, B), i, j),
            Equal.sym(B.Q, Mat.mat_at(Mat.mat_transpose(c, B), i, j), Mat.mat_at(B, j, i),
              Mat.mat_at_transpose(c, B, mat_shape_all_len(r, c, B, hb), i, j)))))

def mat_transpose_congr(+r: Nat, +c: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: Mat.mat_shape(r, c, A), +hb: Mat.mat_shape(r, c, B), +hab: Mat.mat_eq(A, B)) ->
  Mat.mat_eq(Mat.mat_transpose(c, A), Mat.mat_transpose(c, B)):
  mat_eq_of_at_lt(~TransCongrEnv, ~TransCongrEnv.c, ~TransCongrEnv.r, ~TransCongrEnv.tA, ~TransCongrEnv.tB,
    ~mat_transpose_congr.entry,
    MkTransCongrEnv{r, c, A, B, ha, hb, hab},
    Mat.mat_shape_transpose(r, c, A, ha), Mat.mat_shape_transpose(r, c, B, hb))

def mat_mul_row_congr(+r1: V.QVec(), +r2: V.QVec(), +Bt1: V.QMat(), +Bt2: V.QMat(),
  +hr: V.qvec_eq(r1, r2), hbt: Mat.mat_eq(Bt1, Bt2)) ->
  V.qvec_eq(Mat.mat_mul_row(r1, Bt1), Mat.mat_mul_row(r2, Bt2)):
  match Bt1 Bt2 hbt:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(V.qvec_eq(Nil{}, Mat.mat_mul_row(r2, Bt2)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(V.qvec_eq(Mat.mat_mul_row(r1, Bt1), Nil{}), e)
    case Con{+c1, t1} Con{+c2, t2} B.AndIntro{hc, ht}:
      B.AndIntro{V.qdot_congr(r1, r2, c1, c2, hr, hc), mat_mul_row_congr(r1, r2, t1, t2, hr, ht)}

def mat_mul_t_congr(+A1: V.QMat(), +A2: V.QMat(), +Bt1: V.QMat(), +Bt2: V.QMat(),
  ha: Mat.mat_eq(A1, A2), +hbt: Mat.mat_eq(Bt1, Bt2)) ->
  Mat.mat_eq(Mat.mat_mul_t(A1, Bt1), Mat.mat_mul_t(A2, Bt2)):
  match A1 A2 ha:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Mat.mat_eq(Nil{}, Mat.mat_mul_t(A2, Bt2)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(Mat.mat_eq(Mat.mat_mul_t(A1, Bt1), Nil{}), e)
    case Con{+r1, t1} Con{+r2, t2} B.AndIntro{hr, ht}:
      B.AndIntro{mat_mul_row_congr(r1, r2, Bt1, Bt2, hr, hbt), mat_mul_t_congr(t1, t2, Bt1, Bt2, ht, hbt)}

def mat_mul_congr(+k: Nat, +c: Nat, +A1: V.QMat(), +A2: V.QMat(), +B1: V.QMat(), +B2: V.QMat(),
  +hb1: Mat.mat_shape(k, c, B1), +hb2: Mat.mat_shape(k, c, B2),
  ha: Mat.mat_eq(A1, A2), hb: Mat.mat_eq(B1, B2)) ->
  Mat.mat_eq(Mat.mat_mul(c, A1, B1), Mat.mat_mul(c, A2, B2)):
  mat_mul_t_congr(A1, A2, Mat.mat_transpose(c, B1), Mat.mat_transpose(c, B2), ha,
    mat_transpose_congr(k, c, B1, B2, hb1, hb2, hb))

# Associativity of matrix multiplication: `(A * B) * C == A * (B * C)` via Fubini `V.qsum_ij_swap`.
type AssocEnv is Data:
  MkAssocEnv{r: Nat, k1: Nat, k2: Nat, c: Nat, A: V.QMat(), B: V.QMat(), C: V.QMat(),
    ha: Mat.mat_shape(r, k1, A), hb: Mat.mat_shape(k1, k2, B), hc: Mat.mat_shape(k2, c, C)}

def AssocEnv.r(+e: AssocEnv) -> Nat:
  match e:
    case MkAssocEnv{r, _, _, _, _, _, _, _, _, _}: r

def AssocEnv.c(+e: AssocEnv) -> Nat:
  match e:
    case MkAssocEnv{_, _, _, c, _, _, _, _, _, _}: c

def AssocEnv.lhs(+e: AssocEnv) -> V.QMat():
  match e:
    case MkAssocEnv{_, _, k2, c, A, B, C, _, _, _}: Mat.mat_mul(c, Mat.mat_mul(k2, A, B), C)

def AssocEnv.rhs(+e: AssocEnv) -> V.QMat():
  match e:
    case MkAssocEnv{_, _, _, c, A, B, C, _, _, _}: Mat.mat_mul(c, A, Mat.mat_mul(c, B, C))

type AssocEntryEnv is Data:
  MkAssocEntryEnv{r: Nat, k1: Nat, k2: Nat, c: Nat, A: V.QMat(), B: V.QMat(), C: V.QMat(),
    ha: Mat.mat_shape(r, k1, A), hb: Mat.mat_shape(k1, k2, B), hc: Mat.mat_shape(k2, c, C),
    i: Nat, j: Nat, hi: N.NatLt(i, r), hj: N.NatLt(j, c)}

def AssocEntryEnv.k1(+e: AssocEntryEnv) -> Nat:
  match e:
    case MkAssocEntryEnv{_, k1, _, _, _, _, _, _, _, _, _, _, _, _}: k1

def AssocEntryEnv.k2(+e: AssocEntryEnv) -> Nat:
  match e:
    case MkAssocEntryEnv{_, _, k2, _, _, _, _, _, _, _, _, _, _, _}: k2

def AssocEntryEnv.lhs_mul(+x: AssocEntryEnv) -> MulEnv:
  match x:
    case MkAssocEntryEnv{_, _, k2x, _, Ax, Bx, Cx, _, _, _, ix, jx, _, _}: MkMulEnv{Mat.mat_mul(k2x, Ax, Bx), Cx, ix, jx}

def AssocEntryEnv.rhs_mul(+x: AssocEntryEnv) -> MulEnv:
  match x:
    case MkAssocEntryEnv{_, _, _, cx, Ax, Bx, Cx, _, _, _, ix, jx, _, _}: MkMulEnv{Ax, Mat.mat_mul(cx, Bx, Cx), ix, jx}

def assoc_triple_term(+e: AssocEntryEnv, +s: Nat, +t: Nat) -> B.Q:
  match e:
    case MkAssocEntryEnv{_, _, _, _, A, B, C, _, _, _, i, j, _, _}:
      B.Q.mul(Mat.mat_at(A, i, s), B.Q.mul(Mat.mat_at(B, s, t), Mat.mat_at(C, t, j)))

def assoc_lhs_outer(+e: AssocEntryEnv, +t: Nat) -> B.Q:
  mul_term(AssocEntryEnv.lhs_mul(e), t)

def assoc_rhs_outer(+e: AssocEntryEnv, +s: Nat) -> B.Q:
  mul_term(AssocEntryEnv.rhs_mul(e), s)

def assoc_lhs_j(+e: AssocEntryEnv, +t: Nat) -> B.Q:
  V.qsum_j(~AssocEntryEnv, ~assoc_triple_term, e, t, AssocEntryEnv.k1(e), 0n)

def assoc_rhs_i(+e: AssocEntryEnv, +s: Nat) -> B.Q:
  V.qsum_i(~AssocEntryEnv, ~assoc_triple_term, e, s, AssocEntryEnv.k2(e), 0n)

def AssocEntryEnv.mulAB(e: AssocEntryEnv, t: Nat) -> MulEnv:
  match e:
    case MkAssocEntryEnv{_, _, _, _, A, B, _, _, _, _, i, _, _, _}: MkMulEnv{A, B, i, t}

def AssocEntryEnv.c_at(e: AssocEntryEnv, t: Nat) -> B.Q:
  match e:
    case MkAssocEntryEnv{_, _, _, _, _, _, C, _, _, _, _, j, _, _}: Mat.mat_at(C, t, j)

def AssocEntryEnv.a_at(e: AssocEntryEnv, s: Nat) -> B.Q:
  match e:
    case MkAssocEntryEnv{_, _, _, _, A, _, _, _, _, _, i, _, _, _}: Mat.mat_at(A, i, s)

def AssocEntryEnv.mulBC(e: AssocEntryEnv, s: Nat) -> MulEnv:
  match e:
    case MkAssocEntryEnv{_, _, _, _, _, B, C, _, _, _, _, j, _, _}: MkMulEnv{B, C, s, j}

def assoc_qsum_j_eq(+e: AssocEntryEnv, +t: Nat, +len: Nat, +start: Nat) ->
  B.Q.eq(
    V.qsum_j(~AssocEntryEnv, ~assoc_triple_term, e, t, len, start),
    B.Q.mul(V.qsum_from(~MulEnv, ~mul_term, AssocEntryEnv.mulAB(e, t), len, start), AssocEntryEnv.c_at(e, t))):
  match e len:
    case MkAssocEntryEnv{_, _, _, _, _, _, C, _, _, _, _, j, _, _} 0n:
      B.Q.eq_sym(B.Q.mul(B.Q.zero(), Mat.mat_at(C, t, j)), B.Q.zero(), B.Q.mul_zero_l(Mat.mat_at(C, t, j)))
    case MkAssocEntryEnv{_, _, _, _, A, B, C, _, _, _, i, j, _, _} 1n+m:
      +a = Mat.mat_at(A, i, start)
      +b = Mat.mat_at(B, start, t)
      +cv = Mat.mat_at(C, t, j)
      +ih = assoc_qsum_j_eq(e, t, m, 1n+start)
      +rest = V.qsum_from(~MulEnv, ~mul_term, MkMulEnv{A, B, i, t}, m, 1n+start)
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(a, B.Q.mul(b, cv)), V.qsum_j(~AssocEntryEnv, ~assoc_triple_term, e, t, m, 1n+start)),
        B.Q.add(B.Q.mul(B.Q.mul(a, b), cv), B.Q.mul(rest, cv)),
        B.Q.mul(B.Q.add(B.Q.mul(a, b), rest), cv),
        B.Q.add_congr(B.Q.mul(a, B.Q.mul(b, cv)), B.Q.mul(B.Q.mul(a, b), cv),
          V.qsum_j(~AssocEntryEnv, ~assoc_triple_term, e, t, m, 1n+start), B.Q.mul(rest, cv),
          B.Q.eq_sym(B.Q.mul(B.Q.mul(a, b), cv), B.Q.mul(a, B.Q.mul(b, cv)), B.Q.mul_assoc(a, b, cv)), ih),
        B.Q.eq_sym(B.Q.mul(B.Q.add(B.Q.mul(a, b), rest), cv), B.Q.add(B.Q.mul(B.Q.mul(a, b), cv), B.Q.mul(rest, cv)),
          B.Q.add_mul_r(B.Q.mul(a, b), rest, cv)))

def assoc_qsum_i_eq(+e: AssocEntryEnv, +s: Nat, +len: Nat, +start: Nat) ->
  B.Q.eq(
    V.qsum_i(~AssocEntryEnv, ~assoc_triple_term, e, s, len, start),
    B.Q.mul(AssocEntryEnv.a_at(e, s), V.qsum_from(~MulEnv, ~mul_term, AssocEntryEnv.mulBC(e, s), len, start))):
  match e len:
    case MkAssocEntryEnv{_, _, _, _, A, _, _, _, _, _, i, _, _, _} 0n:
      B.Q.eq_sym(B.Q.mul(Mat.mat_at(A, i, s), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(Mat.mat_at(A, i, s)))
    case MkAssocEntryEnv{_, _, _, _, A, B, C, _, _, _, i, j, _, _} 1n+m:
      +a = Mat.mat_at(A, i, s)
      +b = Mat.mat_at(B, s, start)
      +cv = Mat.mat_at(C, start, j)
      +ih = assoc_qsum_i_eq(e, s, m, 1n+start)
      +rest = V.qsum_from(~MulEnv, ~mul_term, MkMulEnv{B, C, s, j}, m, 1n+start)
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(a, B.Q.mul(b, cv)), V.qsum_i(~AssocEntryEnv, ~assoc_triple_term, e, s, m, 1n+start)),
        B.Q.add(B.Q.mul(a, B.Q.mul(b, cv)), B.Q.mul(a, rest)),
        B.Q.mul(a, B.Q.add(B.Q.mul(b, cv), rest)),
        B.Q.add_congr(B.Q.mul(a, B.Q.mul(b, cv)), B.Q.mul(a, B.Q.mul(b, cv)),
          V.qsum_i(~AssocEntryEnv, ~assoc_triple_term, e, s, m, 1n+start), B.Q.mul(a, rest),
          B.Q.eq_refl(B.Q.mul(a, B.Q.mul(b, cv))), ih),
        B.Q.eq_sym(B.Q.mul(a, B.Q.add(B.Q.mul(b, cv), rest)), B.Q.add(B.Q.mul(a, B.Q.mul(b, cv)), B.Q.mul(a, rest)),
          B.Q.mul_add(a, B.Q.mul(b, cv), rest)))

def assoc_ji_eq(+e: AssocEntryEnv, +len2: Nat, +s2: Nat) ->
  {V.qsum_ji(~AssocEntryEnv, ~assoc_triple_term, e, AssocEntryEnv.k1(e), 0n, len2, s2) ==
   V.qsum_from(~AssocEntryEnv, ~assoc_lhs_j, e, len2, s2) : B.Q}:
  match len2:
    case 0n: {==}
    case 1n+m2:
      Equal.cong(B.Q, B.Q, t => B.Q.add(assoc_lhs_j(e, s2), t),
        V.qsum_ji(~AssocEntryEnv, ~assoc_triple_term, e, AssocEntryEnv.k1(e), 0n, m2, 1n+s2),
        V.qsum_from(~AssocEntryEnv, ~assoc_lhs_j, e, m2, 1n+s2),
        assoc_ji_eq(e, m2, 1n+s2))

def assoc_ij_eq(+e: AssocEntryEnv, +len1: Nat, +s1: Nat) ->
  {V.qsum_ij(~AssocEntryEnv, ~assoc_triple_term, e, len1, s1, AssocEntryEnv.k2(e), 0n) ==
   V.qsum_from(~AssocEntryEnv, ~assoc_rhs_i, e, len1, s1) : B.Q}:
  match len1:
    case 0n: {==}
    case 1n+m1:
      Equal.cong(B.Q, B.Q, t => B.Q.add(assoc_rhs_i(e, s1), t),
        V.qsum_ij(~AssocEntryEnv, ~assoc_triple_term, e, m1, 1n+s1, AssocEntryEnv.k2(e), 0n),
        V.qsum_from(~AssocEntryEnv, ~assoc_rhs_i, e, m1, 1n+s1),
        assoc_ij_eq(e, m1, 1n+s1))

def assoc_lhs_pt(+e: AssocEntryEnv, +t: Nat, ht: N.NatLt(t, AssocEntryEnv.k2(e))) ->
  B.Q.eq(assoc_lhs_outer(e, t), assoc_lhs_j(e, t)):
  match e ht:
    case MkAssocEntryEnv{r, k1, k2, _, A, B, C, ha, hb, _, i, j, hi, _} ht0:
      +h1 = mat_at_mul_qsum_lt(r, k1, k2, A, B, ha, hb, i, t, hi, ht0)
      +h2 = assoc_qsum_j_eq(e, t, k1, 0n)
      B.Q.eq_trans(
        B.Q.mul(Mat.mat_at(Mat.mat_mul(k2, A, B), i, t), Mat.mat_at(C, t, j)),
        B.Q.mul(V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, B, i, t}, k1), Mat.mat_at(C, t, j)),
        assoc_lhs_j(e, t),
        B.Q.mul_congr(Mat.mat_at(Mat.mat_mul(k2, A, B), i, t), V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, B, i, t}, k1),
          Mat.mat_at(C, t, j), Mat.mat_at(C, t, j), h1, B.Q.eq_refl(Mat.mat_at(C, t, j))),
        B.Q.eq_sym(assoc_lhs_j(e, t),
          B.Q.mul(V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, B, i, t}, k1), Mat.mat_at(C, t, j)), h2))

def assoc_rhs_pt(+e: AssocEntryEnv, +s: Nat, hs: N.NatLt(s, AssocEntryEnv.k1(e))) ->
  B.Q.eq(assoc_rhs_i(e, s), assoc_rhs_outer(e, s)):
  match e hs:
    case MkAssocEntryEnv{_, k1, k2, c, A, B, C, _, hb, hc, i, j, _, hj} hs0:
      +h1 = mat_at_mul_qsum_lt(k1, k2, c, B, C, hb, hc, s, j, hs0, hj)
      +h2 = assoc_qsum_i_eq(e, s, k2, 0n)
      B.Q.eq_trans(
        assoc_rhs_i(e, s),
        B.Q.mul(Mat.mat_at(A, i, s), V.qsum(~MulEnv, ~mul_term, MkMulEnv{B, C, s, j}, k2)),
        B.Q.mul(Mat.mat_at(A, i, s), Mat.mat_at(Mat.mat_mul(c, B, C), s, j)),
        h2,
        B.Q.mul_congr_r(Mat.mat_at(A, i, s), V.qsum(~MulEnv, ~mul_term, MkMulEnv{B, C, s, j}, k2),
          Mat.mat_at(Mat.mat_mul(c, B, C), s, j),
          B.Q.eq_sym(Mat.mat_at(Mat.mat_mul(c, B, C), s, j), V.qsum(~MulEnv, ~mul_term, MkMulEnv{B, C, s, j}, k2), h1)))

def mat_mul_assoc.entry(+e: AssocEnv, +i: Nat, +j: Nat, hi: N.NatLt(i, AssocEnv.r(e)), hj: N.NatLt(j, AssocEnv.c(e))) ->
  B.Q.eq(Mat.mat_at(AssocEnv.lhs(e), i, j), Mat.mat_at(AssocEnv.rhs(e), i, j)):
  match e hi hj:
    case MkAssocEnv{r, k1, k2, c, A, B, C, ha, hb, hc} +hi0 +hj0:
      +ee = {MkAssocEntryEnv{r, k1, k2, c, A, B, C, ha, hb, hc, i, j, hi0, hj0} : AssocEntryEnv}
      +hab = Mat.mat_shape_mul(r, k1, k2, A, B, ha, hb)
      +hbc = Mat.mat_shape_mul(k1, k2, c, B, C, hb, hc)
      +hL1 = mat_at_mul_qsum_lt(r, k2, c, Mat.mat_mul(k2, A, B), C, hab, hc, i, j, hi0, hj0)
      +hL2 = B.Q.eq_sym(
        V.qsum(~AssocEntryEnv, ~assoc_lhs_outer, ee, k2),
        V.qsum(~MulEnv, ~mul_term, MkMulEnv{Mat.mat_mul(k2, A, B), C, i, j}, k2),
        qsum_from_reindex(~AssocEntryEnv, ~MulEnv, ~assoc_lhs_outer, ~mul_term,
          ~AssocEntryEnv.lhs_mul, ~(+x => +t => B.Q.eq_refl(assoc_lhs_outer(x, t))), ee, k2, 0n))
      +hL3 = qsum_eq_lt(~AssocEntryEnv, ~AssocEntryEnv.k2, ~assoc_lhs_outer, ~assoc_lhs_j, ~assoc_lhs_pt, ee)
      +hL4 = q_eq_of_eq(V.qsum(~AssocEntryEnv, ~assoc_lhs_j, ee, k2),
        V.qsum_ji(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
        Equal.sym(B.Q, V.qsum_ji(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
          V.qsum(~AssocEntryEnv, ~assoc_lhs_j, ee, k2), assoc_ji_eq(ee, k2, 0n)))
      +hSwap = B.Q.eq_sym(
        V.qsum_ij(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
        V.qsum_ji(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
        V.qsum_ij_swap(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n))
      +hR1 = q_eq_of_eq(V.qsum_ij(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
        V.qsum(~AssocEntryEnv, ~assoc_rhs_i, ee, k1), assoc_ij_eq(ee, k1, 0n))
      +hR2 = qsum_eq_lt(~AssocEntryEnv, ~AssocEntryEnv.k1, ~assoc_rhs_i, ~assoc_rhs_outer, ~assoc_rhs_pt, ee)
      +hR3 = qsum_from_reindex(~AssocEntryEnv, ~MulEnv, ~assoc_rhs_outer, ~mul_term,
        ~AssocEntryEnv.rhs_mul, ~(+x => +s => B.Q.eq_refl(assoc_rhs_outer(x, s))), ee, k1, 0n)
      +hR4 = B.Q.eq_sym(Mat.mat_at(Mat.mat_mul(c, A, Mat.mat_mul(c, B, C)), i, j),
        V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, Mat.mat_mul(c, B, C), i, j}, k1),
        mat_at_mul_qsum_lt(r, k1, c, A, Mat.mat_mul(c, B, C), ha, hbc, i, j, hi0, hj0))
      B.Q.eq_trans(Mat.mat_at(AssocEnv.lhs(e), i, j),
        V.qsum_ji(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
        Mat.mat_at(AssocEnv.rhs(e), i, j),
        B.Q.eq_trans(Mat.mat_at(AssocEnv.lhs(e), i, j),
          V.qsum(~AssocEntryEnv, ~assoc_lhs_outer, ee, k2),
          V.qsum_ji(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
          B.Q.eq_trans(Mat.mat_at(AssocEnv.lhs(e), i, j),
            V.qsum(~MulEnv, ~mul_term, MkMulEnv{Mat.mat_mul(k2, A, B), C, i, j}, k2),
            V.qsum(~AssocEntryEnv, ~assoc_lhs_outer, ee, k2), hL1, hL2),
          B.Q.eq_trans(V.qsum(~AssocEntryEnv, ~assoc_lhs_outer, ee, k2),
            V.qsum(~AssocEntryEnv, ~assoc_lhs_j, ee, k2),
            V.qsum_ji(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n), hL3, hL4)),
        B.Q.eq_trans(V.qsum_ji(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
          V.qsum_ij(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
          Mat.mat_at(AssocEnv.rhs(e), i, j), hSwap,
          B.Q.eq_trans(V.qsum_ij(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
            V.qsum(~AssocEntryEnv, ~assoc_rhs_outer, ee, k1),
            Mat.mat_at(AssocEnv.rhs(e), i, j),
            B.Q.eq_trans(V.qsum_ij(~AssocEntryEnv, ~assoc_triple_term, ee, k1, 0n, k2, 0n),
              V.qsum(~AssocEntryEnv, ~assoc_rhs_i, ee, k1),
              V.qsum(~AssocEntryEnv, ~assoc_rhs_outer, ee, k1), hR1, hR2),
            B.Q.eq_trans(V.qsum(~AssocEntryEnv, ~assoc_rhs_outer, ee, k1),
              V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, Mat.mat_mul(c, B, C), i, j}, k1),
              Mat.mat_at(AssocEnv.rhs(e), i, j), hR3, hR4))))

def mat_mul_assoc(+r: Nat, +k1: Nat, +k2: Nat, +c: Nat, +A: V.QMat(), +B: V.QMat(), +C: V.QMat(),
  +ha: Mat.mat_shape(r, k1, A), +hb: Mat.mat_shape(k1, k2, B), +hc: Mat.mat_shape(k2, c, C)) ->
  Mat.mat_eq(Mat.mat_mul(c, Mat.mat_mul(k2, A, B), C), Mat.mat_mul(c, A, Mat.mat_mul(c, B, C))):
  mat_eq_of_at_lt(~AssocEnv, ~AssocEnv.r, ~AssocEnv.c, ~AssocEnv.lhs, ~AssocEnv.rhs, ~mat_mul_assoc.entry,
    MkAssocEnv{r, k1, k2, c, A, B, C, ha, hb, hc},
    Mat.mat_shape_mul(r, k2, c, Mat.mat_mul(k2, A, B), C, Mat.mat_shape_mul(r, k1, k2, A, B, ha, hb), hc),
    Mat.mat_shape_mul(r, k1, c, A, Mat.mat_mul(c, B, C), ha, Mat.mat_shape_mul(k1, k2, c, B, C, hb, hc)))

# --- Transpose of Product, Identity Laws & Scalar Multiplication Laws ---

type MulTransEnv is Data:
  MkMulTransEnv{r: Nat, k: Nat, c: Nat, A: V.QMat(), B: V.QMat(),
    ha: Mat.mat_shape(r, k, A), hb: Mat.mat_shape(k, c, B)}

def MulTransEnv.r(+e: MulTransEnv) -> Nat:
  match e:
    case MkMulTransEnv{r, _, _, _, _, _, _}: r

def MulTransEnv.c(+e: MulTransEnv) -> Nat:
  match e:
    case MkMulTransEnv{_, _, c, _, _, _, _}: c

def MulTransEnv.lhs(+e: MulTransEnv) -> V.QMat():
  match e:
    case MkMulTransEnv{_, _, c, A, B, _, _}: Mat.mat_transpose(c, Mat.mat_mul(c, A, B))

def MulTransEnv.rhs(+e: MulTransEnv) -> V.QMat():
  match e:
    case MkMulTransEnv{r, k, c, A, B, _, _}: Mat.mat_mul(r, Mat.mat_transpose(c, B), Mat.mat_transpose(k, A))

def mat_mul_transpose.entry(+e: MulTransEnv, +i: Nat, +j: Nat,
  _: N.NatLt(i, MulTransEnv.c(e)), _: N.NatLt(j, MulTransEnv.r(e))) ->
  B.Q.eq(Mat.mat_at(MulTransEnv.lhs(e), i, j), Mat.mat_at(MulTransEnv.rhs(e), i, j)):
  match e:
    case MkMulTransEnv{r, k, c, A, B, ha, hb}:
      +hab = Mat.mat_shape_mul(r, k, c, A, B, ha, hb)
      +h1 = q_eq_of_eq(Mat.mat_at(Mat.mat_transpose(c, Mat.mat_mul(c, A, B)), i, j),
        Mat.mat_at(Mat.mat_mul(c, A, B), j, i),
        Mat.mat_at_transpose(c, Mat.mat_mul(c, A, B), mat_shape_all_len(r, c, Mat.mat_mul(c, A, B), hab), i, j))
      +h2 = mat_at_mul_t(A, Mat.mat_transpose(c, B), j, i)
      +h3 = V.qdot_comm(mat_row(A, j), mat_row(Mat.mat_transpose(c, B), i))
      +hinv = Mat.mat_transpose_involutive_eq(r, k, A, ha)
      +h4 = q_eq_of_eq(V.qdot(mat_row(Mat.mat_transpose(c, B), i), mat_row(A, j)),
        V.qdot(mat_row(Mat.mat_transpose(c, B), i), mat_row(Mat.mat_transpose(r, Mat.mat_transpose(k, A)), j)),
        Equal.cong(V.QMat(), B.Q, t => V.qdot(mat_row(Mat.mat_transpose(c, B), i), mat_row(t, j)),
          A, Mat.mat_transpose(r, Mat.mat_transpose(k, A)),
          Equal.sym(V.QMat(), Mat.mat_transpose(r, Mat.mat_transpose(k, A)), A, hinv)))
      +h5 = B.Q.eq_sym(Mat.mat_at(Mat.mat_mul(r, Mat.mat_transpose(c, B), Mat.mat_transpose(k, A)), i, j),
        V.qdot(mat_row(Mat.mat_transpose(c, B), i), mat_row(Mat.mat_transpose(r, Mat.mat_transpose(k, A)), j)),
        mat_at_mul_t(Mat.mat_transpose(c, B), Mat.mat_transpose(r, Mat.mat_transpose(k, A)), i, j))
      B.Q.eq_trans(Mat.mat_at(MulTransEnv.lhs(e), i, j),
        V.qdot(mat_row(A, j), mat_row(Mat.mat_transpose(c, B), i)),
        Mat.mat_at(MulTransEnv.rhs(e), i, j),
        B.Q.eq_trans(Mat.mat_at(MulTransEnv.lhs(e), i, j), Mat.mat_at(Mat.mat_mul(c, A, B), j, i),
          V.qdot(mat_row(A, j), mat_row(Mat.mat_transpose(c, B), i)), h1, h2),
        B.Q.eq_trans(V.qdot(mat_row(A, j), mat_row(Mat.mat_transpose(c, B), i)),
          V.qdot(mat_row(Mat.mat_transpose(c, B), i), mat_row(A, j)),
          Mat.mat_at(MulTransEnv.rhs(e), i, j), h3,
          B.Q.eq_trans(V.qdot(mat_row(Mat.mat_transpose(c, B), i), mat_row(A, j)),
            V.qdot(mat_row(Mat.mat_transpose(c, B), i), mat_row(Mat.mat_transpose(r, Mat.mat_transpose(k, A)), j)),
            Mat.mat_at(MulTransEnv.rhs(e), i, j), h4, h5)))

def mat_mul_transpose(+r: Nat, +k: Nat, +c: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: Mat.mat_shape(r, k, A), +hb: Mat.mat_shape(k, c, B)) ->
  Mat.mat_eq(Mat.mat_transpose(c, Mat.mat_mul(c, A, B)),
             Mat.mat_mul(r, Mat.mat_transpose(c, B), Mat.mat_transpose(k, A))):
  mat_eq_of_at_lt(~MulTransEnv, ~MulTransEnv.c, ~MulTransEnv.r, ~MulTransEnv.lhs, ~MulTransEnv.rhs,
    ~mat_mul_transpose.entry,
    MkMulTransEnv{r, k, c, A, B, ha, hb},
    Mat.mat_shape_transpose(r, c, Mat.mat_mul(c, A, B), Mat.mat_shape_mul(r, k, c, A, B, ha, hb)),
    Mat.mat_shape_mul(c, k, r, Mat.mat_transpose(c, B), Mat.mat_transpose(k, A),
      Mat.mat_shape_transpose(k, c, B, hb), Mat.mat_shape_transpose(r, k, A, ha)))

def qvec_at_zero(+m: Nat, +j: Nat) -> {V.qvec_at(V.qvec_zero(m), j) == B.Q.zero() : B.Q}:
  match m j:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n+m1 1n+j1: qvec_at_zero(m1, j1)

def qvec_at_basis_sym(+n: Nat, +i: Nat, +j: Nat) ->
  {V.qvec_at(Mat.qvec_basis(n, i), j) == V.qvec_at(Mat.qvec_basis(n, j), i) : B.Q}:
  match n i j:
    case 0n _ _: {==}
    case 1n+_ 0n 0n: {==}
    case 1n+m 0n 1n+j1:
      Equal.trans(B.Q, V.qvec_at(V.qvec_zero(m), j1), B.Q.zero(), B.Q.zero(),
        qvec_at_zero(m, j1), {==})
    case 1n+m 1n+i1 0n:
      Equal.sym(B.Q, V.qvec_at(V.qvec_zero(m), i1), B.Q.zero(), qvec_at_zero(m, i1))
    case 1n+m 1n+i1 1n+j1: qvec_at_basis_sym(m, i1, j1)

def qdot_basis_l(+n: Nat, +i: Nat, +v: V.QVec(), hv: {V.qvec_len(v) == n : Nat}) ->
  B.Q.eq(V.qdot(Mat.qvec_basis(n, i), v), V.qvec_at(v, i)):
  match n i v hv:
    case 0n _ Nil{} _: B.Q.eq_refl(B.Q.zero())
    case 0n _ Con{_, xs} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), V.qvec_at(v, i)), N.nat_succ_ne_zero(V.qvec_len(xs), h0))
    case 1n+m _ Nil{} h0: B.Empty.elim(B.Q.eq(V.qdot(Mat.qvec_basis(1n+m, i), Nil{}), B.Q.zero()), N.nat_zero_ne_succ(m, h0))
    case 1n+m 0n Con{+x, +xs} _:
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(B.Q.one(), x), V.qdot(V.qvec_zero(m), xs)),
        B.Q.add(x, B.Q.zero()), x,
        B.Q.add_congr(B.Q.mul(B.Q.one(), x), x, V.qdot(V.qvec_zero(m), xs), B.Q.zero(),
          B.Q.mul_one_l(x), V.qdot_all_zero_l(V.qvec_zero(m), xs, V.qvec_zero_all_zero(m))),
        B.Q.add_zero_r(x))
    case 1n+m 1n+i1 Con{+x, +xs} h1:
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(B.Q.zero(), x), V.qdot(Mat.qvec_basis(m, i1), xs)),
        B.Q.add(B.Q.zero(), V.qvec_at(xs, i1)), V.qvec_at(xs, i1),
        B.Q.add_congr(B.Q.mul(B.Q.zero(), x), B.Q.zero(),
          V.qdot(Mat.qvec_basis(m, i1), xs), V.qvec_at(xs, i1),
          B.Q.mul_zero_l(x), qdot_basis_l(m, i1, xs, N.nat_succ_inj(V.qvec_len(xs), m, h1))),
        B.Q.add_zero_l(V.qvec_at(xs, i1)))

def mat_row_id_go(+cols: Nat, +rem: Nat, +idx: Nat, +i: Nat, hi: N.NatLt(i, rem)) ->
  {mat_row(Mat.mat_id.go(cols, rem, idx), i) == Mat.qvec_basis(cols, Nat.add(idx, i)) : V.QVec()}:
  match rem i hi:
    case 0n _ h0: B.Empty.elim({Nil{} == Mat.qvec_basis(cols, Nat.add(idx, i)) : V.QVec()}, nat_lt_zero(i, h0))
    case 1n+_ 0n _:
      Equal.cong(Nat, V.QVec(), t => Mat.qvec_basis(cols, t), idx, Nat.add(idx, 0n),
        Equal.sym(Nat, Nat.add(idx, 0n), idx, N.nat_add_zero_r(idx)))
    case 1n+r1 1n+i1 hi1:
      Equal.trans(V.QVec(),
        mat_row(Mat.mat_id.go(cols, r1, 1n+idx), i1),
        Mat.qvec_basis(cols, 1n+Nat.add(idx, i1)),
        Mat.qvec_basis(cols, Nat.add(idx, 1n+i1)),
        mat_row_id_go(cols, r1, 1n+idx, i1, V.nat_lt_succ_inj(i1, r1, hi1)),
        Equal.cong(Nat, V.QVec(), t => Mat.qvec_basis(cols, t), 1n+Nat.add(idx, i1), Nat.add(idx, 1n+i1),
          Equal.sym(Nat, Nat.add(idx, 1n+i1), 1n+Nat.add(idx, i1), N.nat_add_succ_r(idx, i1))))

def mat_row_id(+n: Nat, +i: Nat, hi: N.NatLt(i, n)) ->
  {mat_row(Mat.mat_id(n), i) == Mat.qvec_basis(n, i) : V.QVec()}:
  mat_row_id_go(n, n, 0n, i, hi)

def mat_at_id(+n: Nat, +i: Nat, +j: Nat, hi: N.NatLt(i, n)) ->
  {Mat.mat_at(Mat.mat_id(n), i, j) == V.qvec_at(Mat.qvec_basis(n, i), j) : B.Q}:
  Equal.trans(B.Q, Mat.mat_at(Mat.mat_id(n), i, j), V.qvec_at(mat_row(Mat.mat_id(n), i), j),
    V.qvec_at(Mat.qvec_basis(n, i), j),
    mat_at_eq_row_at(Mat.mat_id(n), i, j),
    Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, j), mat_row(Mat.mat_id(n), i), Mat.qvec_basis(n, i), mat_row_id(n, i, hi)))

def qvec_at_basis_diag(+n: Nat, +i: Nat, hi: N.NatLt(i, n)) -> {V.qvec_at(Mat.qvec_basis(n, i), i) == B.Q.one() : B.Q}:
  match n i hi:
    case 0n _ h0: B.Empty.elim({B.Q.zero() == B.Q.one() : B.Q}, nat_lt_zero(i, h0))
    case 1n+_ 0n _: {==}
    case 1n+m 1n+i1 hi1: qvec_at_basis_diag(m, i1, V.nat_lt_succ_inj(i1, m, hi1))

def qvec_at_basis_ne(+n: Nat, +i: Nat, +j: Nat, hne: B.Not({i == j : Nat})) ->
  {V.qvec_at(Mat.qvec_basis(n, i), j) == B.Q.zero() : B.Q}:
  match n i j:
    case 0n _ _: {==}
    case 1n+_ 0n 0n: B.Empty.elim({B.Q.one() == B.Q.zero() : B.Q}, hne({==}))
    case 1n+m 0n 1n+j1: qvec_at_zero(m, j1)
    case 1n+_ 1n+_ 0n: {==}
    case 1n+m 1n+i1 1n+j1:
      qvec_at_basis_ne(m, i1, j1, he => hne(Equal.cong(Nat, Nat, t => 1n+t, i1, j1, he)))

def mat_transpose_id.entry(+n: Nat, +i: Nat, +j: Nat, hi: N.NatLt(i, n), hj: N.NatLt(j, n)) ->
  B.Q.eq(Mat.mat_at(Mat.mat_transpose(n, Mat.mat_id(n)), i, j), Mat.mat_at(Mat.mat_id(n), i, j)):
  +hs = Mat.mat_shape_id(n)
  q_eq_of_eq(Mat.mat_at(Mat.mat_transpose(n, Mat.mat_id(n)), i, j), Mat.mat_at(Mat.mat_id(n), i, j),
    Equal.trans(B.Q,
      Mat.mat_at(Mat.mat_transpose(n, Mat.mat_id(n)), i, j),
      Mat.mat_at(Mat.mat_id(n), j, i),
      Mat.mat_at(Mat.mat_id(n), i, j),
      Mat.mat_at_transpose(n, Mat.mat_id(n), mat_shape_all_len(n, n, Mat.mat_id(n), hs), i, j),
      Equal.trans(B.Q, Mat.mat_at(Mat.mat_id(n), j, i), V.qvec_at(Mat.qvec_basis(n, j), i), Mat.mat_at(Mat.mat_id(n), i, j),
        mat_at_id(n, j, i, hj),
        Equal.trans(B.Q, V.qvec_at(Mat.qvec_basis(n, j), i), V.qvec_at(Mat.qvec_basis(n, i), j), Mat.mat_at(Mat.mat_id(n), i, j),
          qvec_at_basis_sym(n, j, i),
          Equal.sym(B.Q, Mat.mat_at(Mat.mat_id(n), i, j), V.qvec_at(Mat.qvec_basis(n, i), j), mat_at_id(n, i, j, hi))))))

def mat_transpose_id(+n: Nat) -> Mat.mat_eq(Mat.mat_transpose(n, Mat.mat_id(n)), Mat.mat_id(n)):
  mat_eq_of_at_lt(~Nat, ~(+m => m), ~(+m => m), ~(+m => Mat.mat_transpose(m, Mat.mat_id(m))), ~(+m => Mat.mat_id(m)),
    ~mat_transpose_id.entry, n, Mat.mat_shape_transpose(n, n, Mat.mat_id(n), Mat.mat_shape_id(n)), Mat.mat_shape_id(n))

type IdMulEnv is Data:
  MkIdMulEnv{r: Nat, c: Nat, A: V.QMat(), ha: Mat.mat_shape(r, c, A)}

def IdMulEnv.r(+e: IdMulEnv) -> Nat:
  match e:
    case MkIdMulEnv{r, _, _, _}: r

def IdMulEnv.c(+e: IdMulEnv) -> Nat:
  match e:
    case MkIdMulEnv{_, c, _, _}: c

def IdMulEnv.lhs(+e: IdMulEnv) -> V.QMat():
  match e:
    case MkIdMulEnv{r, c, A, _}: Mat.mat_mul(c, Mat.mat_id(r), A)

def IdMulEnv.rhs(+e: IdMulEnv) -> V.QMat():
  match e:
    case MkIdMulEnv{_, _, A, _}: A

def mat_mul_id_l.entry(+e: IdMulEnv, +i: Nat, +j: Nat, hi: N.NatLt(i, IdMulEnv.r(e)), hj: N.NatLt(j, IdMulEnv.c(e))) ->
  B.Q.eq(Mat.mat_at(IdMulEnv.lhs(e), i, j), Mat.mat_at(IdMulEnv.rhs(e), i, j)):
  match e hi hj:
    case MkIdMulEnv{r, c, A, ha} hi0 hj0:
      +At = Mat.mat_transpose(c, A)
      +hat = Mat.mat_shape_transpose(r, c, A, ha)
      +h1 = mat_at_mul_t(Mat.mat_id(r), At, i, j)
      +h2 = q_eq_of_eq(V.qdot(mat_row(Mat.mat_id(r), i), mat_row(At, j)),
        V.qdot(Mat.qvec_basis(r, i), mat_row(At, j)),
        Equal.cong(V.QVec(), B.Q, t => V.qdot(t, mat_row(At, j)), mat_row(Mat.mat_id(r), i), Mat.qvec_basis(r, i), mat_row_id(r, i, hi0)))
      +h3 = qdot_basis_l(r, i, mat_row(At, j), mat_row_len(c, r, At, hat, j, hj0))
      +h4 = q_eq_of_eq(V.qvec_at(mat_row(At, j), i), Mat.mat_at(A, i, j),
        Equal.trans(B.Q, V.qvec_at(mat_row(At, j), i), Mat.mat_at(At, j, i), Mat.mat_at(A, i, j),
          Equal.sym(B.Q, Mat.mat_at(At, j, i), V.qvec_at(mat_row(At, j), i), mat_at_eq_row_at(At, j, i)),
          Mat.mat_at_transpose(c, A, mat_shape_all_len(r, c, A, ha), j, i)))
      B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(c, Mat.mat_id(r), A), i, j), V.qdot(Mat.qvec_basis(r, i), mat_row(At, j)), Mat.mat_at(A, i, j),
        B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(c, Mat.mat_id(r), A), i, j), V.qdot(mat_row(Mat.mat_id(r), i), mat_row(At, j)),
          V.qdot(Mat.qvec_basis(r, i), mat_row(At, j)), h1, h2),
        B.Q.eq_trans(V.qdot(Mat.qvec_basis(r, i), mat_row(At, j)), V.qvec_at(mat_row(At, j), i), Mat.mat_at(A, i, j), h3, h4))

def mat_mul_id_l(+r: Nat, +c: Nat, +A: V.QMat(), +ha: Mat.mat_shape(r, c, A)) ->
  Mat.mat_eq(Mat.mat_mul(c, Mat.mat_id(r), A), A):
  mat_eq_of_at_lt(~IdMulEnv, ~IdMulEnv.r, ~IdMulEnv.c, ~IdMulEnv.lhs, ~IdMulEnv.rhs, ~mat_mul_id_l.entry,
    MkIdMulEnv{r, c, A, ha},
    Mat.mat_shape_mul(r, r, c, Mat.mat_id(r), A, Mat.mat_shape_id(r), ha), ha)

def mat_mul_id_r(+r: Nat, +c: Nat, +A: V.QMat(), +ha: Mat.mat_shape(r, c, A)) ->
  Mat.mat_eq(Mat.mat_mul(c, A, Mat.mat_id(c)), A):
  +At = Mat.mat_transpose(c, A)
  +hat = Mat.mat_shape_transpose(r, c, A, ha)
  +h1 = mat_mul_transpose(r, c, c, A, Mat.mat_id(c), ha, Mat.mat_shape_id(c))
  +h2 = mat_mul_congr(c, r, Mat.mat_transpose(c, Mat.mat_id(c)), Mat.mat_id(c), At, At, hat, hat,
    mat_transpose_id(c), Mat.mat_eq_refl(At))
  +h3 = mat_mul_id_l(c, r, At, hat)
  +ht = Mat.mat_eq_trans(Mat.mat_transpose(c, Mat.mat_mul(c, A, Mat.mat_id(c))),
    Mat.mat_mul(r, Mat.mat_transpose(c, Mat.mat_id(c)), At), At, h1,
    Mat.mat_eq_trans(Mat.mat_mul(r, Mat.mat_transpose(c, Mat.mat_id(c)), At),
      Mat.mat_mul(r, Mat.mat_id(c), At), At, h2, h3))
  +hprod = Mat.mat_shape_mul(r, c, c, A, Mat.mat_id(c), ha, Mat.mat_shape_id(c))
  Mat.mat_eq_trans(Mat.mat_mul(c, A, Mat.mat_id(c)),
    Mat.mat_transpose(r, Mat.mat_transpose(c, Mat.mat_mul(c, A, Mat.mat_id(c)))), A,
    Mat.mat_eq_sym(Mat.mat_transpose(r, Mat.mat_transpose(c, Mat.mat_mul(c, A, Mat.mat_id(c)))),
      Mat.mat_mul(c, A, Mat.mat_id(c)), Mat.mat_transpose_involutive(r, c, Mat.mat_mul(c, A, Mat.mat_id(c)), hprod)),
    Mat.mat_eq_trans(Mat.mat_transpose(r, Mat.mat_transpose(c, Mat.mat_mul(c, A, Mat.mat_id(c)))),
      Mat.mat_transpose(r, At), A,
      mat_transpose_congr(c, r, Mat.mat_transpose(c, Mat.mat_mul(c, A, Mat.mat_id(c))), At,
        Mat.mat_shape_transpose(r, c, Mat.mat_mul(c, A, Mat.mat_id(c)), hprod), hat, ht),
      Mat.mat_transpose_involutive(r, c, A, ha)))

type ScaleTransEnv is Data:
  MkScaleTransEnv{r: Nat, c: Nat, s: B.Q, A: V.QMat(), ha: Mat.mat_shape(r, c, A)}

def ScaleTransEnv.r(+e: ScaleTransEnv) -> Nat:
  match e:
    case MkScaleTransEnv{r, _, _, _, _}: r

def ScaleTransEnv.c(+e: ScaleTransEnv) -> Nat:
  match e:
    case MkScaleTransEnv{_, c, _, _, _}: c

def ScaleTransEnv.lhs(+e: ScaleTransEnv) -> V.QMat():
  match e:
    case MkScaleTransEnv{_, c, s, A, _}: Mat.mat_transpose(c, mat_scale(s, A))

def ScaleTransEnv.rhs(+e: ScaleTransEnv) -> V.QMat():
  match e:
    case MkScaleTransEnv{_, c, s, A, _}: mat_scale(s, Mat.mat_transpose(c, A))

def mat_scale_transpose.entry(+e: ScaleTransEnv, +i: Nat, +j: Nat,
  _: N.NatLt(i, ScaleTransEnv.c(e)), _: N.NatLt(j, ScaleTransEnv.r(e))) ->
  B.Q.eq(Mat.mat_at(ScaleTransEnv.lhs(e), i, j), Mat.mat_at(ScaleTransEnv.rhs(e), i, j)):
  match e:
    case MkScaleTransEnv{r, c, s, A, ha}:
      +hsa = mat_shape_scale(r, c, s, A, ha)
      B.Q.eq_trans(Mat.mat_at(Mat.mat_transpose(c, mat_scale(s, A)), i, j),
        B.Q.mul(s, Mat.mat_at(A, j, i)),
        Mat.mat_at(mat_scale(s, Mat.mat_transpose(c, A)), i, j),
        B.Q.eq_trans(Mat.mat_at(Mat.mat_transpose(c, mat_scale(s, A)), i, j),
          Mat.mat_at(mat_scale(s, A), j, i), B.Q.mul(s, Mat.mat_at(A, j, i)),
          q_eq_of_eq(Mat.mat_at(Mat.mat_transpose(c, mat_scale(s, A)), i, j), Mat.mat_at(mat_scale(s, A), j, i),
            Mat.mat_at_transpose(c, mat_scale(s, A), mat_shape_all_len(r, c, mat_scale(s, A), hsa), i, j)),
          mat_at_scale(s, A, j, i)),
        B.Q.eq_trans(B.Q.mul(s, Mat.mat_at(A, j, i)),
          B.Q.mul(s, Mat.mat_at(Mat.mat_transpose(c, A), i, j)),
          Mat.mat_at(mat_scale(s, Mat.mat_transpose(c, A)), i, j),
          B.Q.mul_congr_r(s, Mat.mat_at(A, j, i), Mat.mat_at(Mat.mat_transpose(c, A), i, j),
            q_eq_of_eq(Mat.mat_at(A, j, i), Mat.mat_at(Mat.mat_transpose(c, A), i, j),
              Equal.sym(B.Q, Mat.mat_at(Mat.mat_transpose(c, A), i, j), Mat.mat_at(A, j, i),
                Mat.mat_at_transpose(c, A, mat_shape_all_len(r, c, A, ha), i, j)))),
          B.Q.eq_sym(Mat.mat_at(mat_scale(s, Mat.mat_transpose(c, A)), i, j),
            B.Q.mul(s, Mat.mat_at(Mat.mat_transpose(c, A), i, j)),
            mat_at_scale(s, Mat.mat_transpose(c, A), i, j))))

def mat_scale_transpose(+r: Nat, +c: Nat, +s: B.Q, +A: V.QMat(), +ha: Mat.mat_shape(r, c, A)) ->
  Mat.mat_eq(Mat.mat_transpose(c, mat_scale(s, A)), mat_scale(s, Mat.mat_transpose(c, A))):
  mat_eq_of_at_lt(~ScaleTransEnv, ~ScaleTransEnv.c, ~ScaleTransEnv.r, ~ScaleTransEnv.lhs, ~ScaleTransEnv.rhs,
    ~mat_scale_transpose.entry, MkScaleTransEnv{r, c, s, A, ha},
    Mat.mat_shape_transpose(r, c, mat_scale(s, A), mat_shape_scale(r, c, s, A, ha)),
    mat_shape_scale(c, r, s, Mat.mat_transpose(c, A), Mat.mat_shape_transpose(r, c, A, ha)))

def mat_scale_mul_row(+s: B.Q, +row: V.QVec(), +Bt: V.QMat()) ->
  V.qvec_eq(Mat.mat_mul_row(V.qvec_scale(s, row), Bt), V.qvec_scale(s, Mat.mat_mul_row(row, Bt))):
  match Bt:
    case Nil{}: Unit{}
    case Con{+col, rest}:
      B.AndIntro{V.qdot_scale_l(s, row, col), mat_scale_mul_row(s, row, rest)}

def mat_scale_mul_t_l(+s: B.Q, +A: V.QMat(), +Bt: V.QMat()) ->
  Mat.mat_eq(Mat.mat_mul_t(mat_scale(s, A), Bt), mat_scale(s, Mat.mat_mul_t(A, Bt))):
  match A:
    case Nil{}: Unit{}
    case Con{+row, rest}:
      B.AndIntro{mat_scale_mul_row(s, row, Bt), mat_scale_mul_t_l(s, rest, Bt)}

def mat_scale_mul_l(+c: Nat, +s: B.Q, +A: V.QMat(), +B: V.QMat()) ->
  Mat.mat_eq(Mat.mat_mul(c, mat_scale(s, A), B), mat_scale(s, Mat.mat_mul(c, A, B))):
  mat_scale_mul_t_l(s, A, Mat.mat_transpose(c, B))

def mat_scale_mul_r(+r: Nat, +k: Nat, +c: Nat, +s: B.Q, +A: V.QMat(), +B: V.QMat(),
  +ha: Mat.mat_shape(r, k, A), +hb: Mat.mat_shape(k, c, B)) ->
  Mat.mat_eq(Mat.mat_mul(c, A, mat_scale(s, B)), mat_scale(s, Mat.mat_mul(c, A, B))):
  +hsb = mat_shape_scale(k, c, s, B, hb)
  +hprod = Mat.mat_shape_mul(r, k, c, A, mat_scale(s, B), ha, hsb)
  +hprod0 = Mat.mat_shape_mul(r, k, c, A, B, ha, hb)
  +At = Mat.mat_transpose(k, A)
  +Bt = Mat.mat_transpose(c, B)
  +hat = Mat.mat_shape_transpose(r, k, A, ha)
  +hbt = Mat.mat_shape_transpose(k, c, B, hb)
  +h1 = mat_mul_transpose(r, k, c, A, mat_scale(s, B), ha, hsb)
  +h2 = mat_mul_congr(k, r, Mat.mat_transpose(c, mat_scale(s, B)), mat_scale(s, Bt), At, At, hat, hat,
    mat_scale_transpose(k, c, s, B, hb), Mat.mat_eq_refl(At))
  +h3 = mat_scale_mul_l(r, s, Bt, At)
  +h4 = mat_scale_congr(s, s, Mat.mat_mul(r, Bt, At), Mat.mat_transpose(c, Mat.mat_mul(c, A, B)),
    B.Q.eq_refl(s),
    Mat.mat_eq_sym(Mat.mat_transpose(c, Mat.mat_mul(c, A, B)), Mat.mat_mul(r, Bt, At),
      mat_mul_transpose(r, k, c, A, B, ha, hb)))
  +h5 = Mat.mat_eq_sym(Mat.mat_transpose(c, mat_scale(s, Mat.mat_mul(c, A, B))),
    mat_scale(s, Mat.mat_transpose(c, Mat.mat_mul(c, A, B))),
    mat_scale_transpose(r, c, s, Mat.mat_mul(c, A, B), hprod0))
  +ht = Mat.mat_eq_trans(Mat.mat_transpose(c, Mat.mat_mul(c, A, mat_scale(s, B))),
    mat_scale(s, Mat.mat_mul(r, Bt, At)),
    Mat.mat_transpose(c, mat_scale(s, Mat.mat_mul(c, A, B))),
    Mat.mat_eq_trans(Mat.mat_transpose(c, Mat.mat_mul(c, A, mat_scale(s, B))),
      Mat.mat_mul(r, Mat.mat_transpose(c, mat_scale(s, B)), At),
      mat_scale(s, Mat.mat_mul(r, Bt, At)), h1,
      Mat.mat_eq_trans(Mat.mat_mul(r, Mat.mat_transpose(c, mat_scale(s, B)), At),
        Mat.mat_mul(r, mat_scale(s, Bt), At), mat_scale(s, Mat.mat_mul(r, Bt, At)), h2, h3)),
    Mat.mat_eq_trans(mat_scale(s, Mat.mat_mul(r, Bt, At)),
      mat_scale(s, Mat.mat_transpose(c, Mat.mat_mul(c, A, B))),
      Mat.mat_transpose(c, mat_scale(s, Mat.mat_mul(c, A, B))), h4, h5))
  Mat.mat_eq_trans(Mat.mat_mul(c, A, mat_scale(s, B)),
    Mat.mat_transpose(r, Mat.mat_transpose(c, Mat.mat_mul(c, A, mat_scale(s, B)))),
    mat_scale(s, Mat.mat_mul(c, A, B)),
    Mat.mat_eq_sym(Mat.mat_transpose(r, Mat.mat_transpose(c, Mat.mat_mul(c, A, mat_scale(s, B)))),
      Mat.mat_mul(c, A, mat_scale(s, B)), Mat.mat_transpose_involutive(r, c, Mat.mat_mul(c, A, mat_scale(s, B)), hprod)),
    Mat.mat_eq_trans(Mat.mat_transpose(r, Mat.mat_transpose(c, Mat.mat_mul(c, A, mat_scale(s, B)))),
      Mat.mat_transpose(r, Mat.mat_transpose(c, mat_scale(s, Mat.mat_mul(c, A, B)))),
      mat_scale(s, Mat.mat_mul(c, A, B)),
      mat_transpose_congr(c, r, Mat.mat_transpose(c, Mat.mat_mul(c, A, mat_scale(s, B))),
        Mat.mat_transpose(c, mat_scale(s, Mat.mat_mul(c, A, B))),
        Mat.mat_shape_transpose(r, c, Mat.mat_mul(c, A, mat_scale(s, B)), hprod),
        Mat.mat_shape_transpose(r, c, mat_scale(s, Mat.mat_mul(c, A, B)), mat_shape_scale(r, c, s, Mat.mat_mul(c, A, B), hprod0)),
        ht),
      Mat.mat_transpose_involutive(r, c, mat_scale(s, Mat.mat_mul(c, A, B)),
        mat_shape_scale(r, c, s, Mat.mat_mul(c, A, B), hprod0))))

# --- Minor, Drop & Row-Operation Lemmas ---

def qvec_at_drop_at(+v: V.QVec(), +j: Nat, +c: Nat) ->
  {V.qvec_at(qvec_drop_at(v, j), c) == V.qvec_at(v, skip_idx(j, c)) : B.Q}:
  match v j c:
    case Nil{} _ _: {==}
    case Con{_, _} 0n _: {==}
    case Con{_, _} 1n+_ 0n: {==}
    case Con{_, xs} 1n+j1 1n+c1: qvec_at_drop_at(xs, j1, c1)

def qvec_drop_at_len(+c1: Nat, +v: V.QVec(), +j: Nat,
  hv: {V.qvec_len(v) == 1n+c1 : Nat}, hj: N.NatLt(j, 1n+c1)) ->
  {V.qvec_len(qvec_drop_at(v, j)) == c1 : Nat}:
  match c1 v j hv hj:
    case _ Nil{} _ h0 _: B.Empty.elim({0n == c1 : Nat}, N.nat_zero_ne_succ(c1, h0))
    case _ Con{_, xs} 0n h1 _: N.nat_succ_inj(V.qvec_len(xs), c1, h1)
    case 0n Con{_, _} 1n+j1 _ hj1:
      B.Empty.elim({1n+V.qvec_len(qvec_drop_at(V.qvec_tail(v), j1)) == 0n : Nat},
        nat_lt_zero(j1, V.nat_lt_succ_inj(j1, 0n, hj1)))
    case 1n+c2 Con{_, xs} 1n+j1 h1 hj1:
      Equal.cong(Nat, Nat, t => 1n+t, V.qvec_len(qvec_drop_at(xs, j1)), c2,
        qvec_drop_at_len(c2, xs, j1, N.nat_succ_inj(V.qvec_len(xs), 1n+c2, h1), V.nat_lt_succ_inj(j1, 1n+c2, hj1)))

def qvec_drop_at_congr(+u: V.QVec(), +v: V.QVec(), h: V.qvec_eq(u, v), +j: Nat) ->
  V.qvec_eq(qvec_drop_at(u, j), qvec_drop_at(v, j)):
  match u v h j:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{_, _} e _: B.Empty.elim(V.qvec_eq(Nil{}, qvec_drop_at(v, j)), e)
    case Con{_, _} Nil{} e _: B.Empty.elim(V.qvec_eq(qvec_drop_at(u, j), Nil{}), e)
    case Con{_, _} Con{_, _} B.AndIntro{_, hr} 0n: hr
    case Con{_, xs} Con{_, ys} B.AndIntro{hx, hr} 1n+j1:
      B.AndIntro{hx, qvec_drop_at_congr(xs, ys, hr, j1)}

def mat_drop_row_congr(+A: V.QMat(), +B: V.QMat(), h: Mat.mat_eq(A, B), +i: Nat) ->
  Mat.mat_eq(mat_drop_row(A, i), mat_drop_row(B, i)):
  match A B h i:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{_, _} e _: B.Empty.elim(Mat.mat_eq(Nil{}, mat_drop_row(B, i)), e)
    case Con{_, _} Nil{} e _: B.Empty.elim(Mat.mat_eq(mat_drop_row(A, i), Nil{}), e)
    case Con{_, _} Con{_, _} B.AndIntro{_, ht} 0n: ht
    case Con{_, ta} Con{_, tb} B.AndIntro{hr, ht} 1n+i1:
      B.AndIntro{hr, mat_drop_row_congr(ta, tb, ht, i1)}

def mat_drop_col_congr(+A: V.QMat(), +B: V.QMat(), h: Mat.mat_eq(A, B), +j: Nat) ->
  Mat.mat_eq(mat_drop_col(A, j), mat_drop_col(B, j)):
  match A B h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Mat.mat_eq(Nil{}, mat_drop_col(B, j)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(Mat.mat_eq(mat_drop_col(A, j), Nil{}), e)
    case Con{+ra, ta} Con{+rb, tb} B.AndIntro{hr, ht}:
      B.AndIntro{qvec_drop_at_congr(ra, rb, hr, j), mat_drop_col_congr(ta, tb, ht, j)}

def mat_minor_congr(+A: V.QMat(), +B: V.QMat(), h: Mat.mat_eq(A, B), +i: Nat, +j: Nat) ->
  Mat.mat_eq(mat_minor(A, i, j), mat_minor(B, i, j)):
  mat_drop_col_congr(mat_drop_row(A, i), mat_drop_row(B, i), mat_drop_row_congr(A, B, h, i), j)

def mat_drop_row_len(+r1: Nat, +M: V.QMat(), +i: Nat,
  hr: {mat_rows(M) == 1n+r1 : Nat}, hi: N.NatLt(i, 1n+r1)) -> {mat_rows(mat_drop_row(M, i)) == r1 : Nat}:
  match r1 M i hr hi:
    case _ Nil{} _ h0 _: B.Empty.elim({0n == r1 : Nat}, N.nat_zero_ne_succ(r1, h0))
    case _ Con{_, rest} 0n h1 _: N.nat_succ_inj(mat_rows(rest), r1, h1)
    case 0n Con{_, _} 1n+i1 _ hi1:
      B.Empty.elim({1n+mat_rows(mat_drop_row(mat_tail_rows(M), i1)) == 0n : Nat},
        nat_lt_zero(i1, V.nat_lt_succ_inj(i1, 0n, hi1)))
    case 1n+r2 Con{_, rest} 1n+i1 h1 hi1:
      Equal.cong(Nat, Nat, t => 1n+t, mat_rows(mat_drop_row(rest, i1)), r2,
        mat_drop_row_len(r2, rest, i1, N.nat_succ_inj(mat_rows(rest), 1n+r2, h1), V.nat_lt_succ_inj(i1, 1n+r2, hi1)))

def mat_drop_row_all_len(+c: Nat, +M: V.QMat(), +i: Nat, hall: V.AllLen(c, M)) -> V.AllLen(c, mat_drop_row(M, i)):
  match M i hall:
    case Nil{} _ _: Unit{}
    case Con{_, _} 0n B.AndIntro{_, ht}: ht
    case Con{_, rest} 1n+i1 B.AndIntro{hr, ht}: B.AndIntro{hr, mat_drop_row_all_len(c, rest, i1, ht)}

def mat_shape_drop_row(+r1: Nat, +c: Nat, +M: V.QMat(), +i: Nat,
  h: Mat.mat_shape(1n+r1, c, M), hi: N.NatLt(i, 1n+r1)) -> Mat.mat_shape(r1, c, mat_drop_row(M, i)):
  match h:
    case B.AndIntro{hr, hc}: B.AndIntro{mat_drop_row_len(r1, M, i, hr, hi), mat_drop_row_all_len(c, M, i, hc)}

def mat_drop_col_rows(+M: V.QMat(), +j: Nat) -> {mat_rows(mat_drop_col(M, j)) == mat_rows(M) : Nat}:
  match M:
    case Nil{}: {==}
    case Con{_, rest}: Equal.cong(Nat, Nat, t => 1n+t, mat_rows(mat_drop_col(rest, j)), mat_rows(rest), mat_drop_col_rows(rest, j))

def mat_drop_col_all_len(+c1: Nat, +M: V.QMat(), +j: Nat,
  hall: V.AllLen(1n+c1, M), +hj: N.NatLt(j, 1n+c1)) -> V.AllLen(c1, mat_drop_col(M, j)):
  match M hall:
    case Nil{} _: Unit{}
    case Con{+row, rest} B.AndIntro{hr, ht}:
      B.AndIntro{qvec_drop_at_len(c1, row, j, hr, hj), mat_drop_col_all_len(c1, rest, j, ht, hj)}

def mat_shape_drop_col(+r: Nat, +c1: Nat, +M: V.QMat(), +j: Nat,
  h: Mat.mat_shape(r, 1n+c1, M), +hj: N.NatLt(j, 1n+c1)) -> Mat.mat_shape(r, c1, mat_drop_col(M, j)):
  match h:
    case B.AndIntro{hr, hc}:
      B.AndIntro{Equal.trans(Nat, mat_rows(mat_drop_col(M, j)), mat_rows(M), r, mat_drop_col_rows(M, j), hr),
        mat_drop_col_all_len(c1, M, j, hc, hj)}

def mat_shape_minor(+r1: Nat, +c1: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  h: Mat.mat_shape(1n+r1, 1n+c1, M), hi: N.NatLt(i, 1n+r1), hj: N.NatLt(j, 1n+c1)) ->
  Mat.mat_shape(r1, c1, mat_minor(M, i, j)):
  mat_shape_drop_col(r1, c1, mat_drop_row(M, i), j, mat_shape_drop_row(r1, 1n+c1, M, i, h, hi), hj)

def mat_at_drop_row(+M: V.QMat(), +i: Nat, +r: Nat, +c: Nat) ->
  {Mat.mat_at(mat_drop_row(M, i), r, c) == Mat.mat_at(M, skip_idx(i, r), c) : B.Q}:
  match M i r:
    case Nil{} _ _: {==}
    case Con{_, _} 0n _: {==}
    case Con{_, _} 1n+_ 0n: {==}
    case Con{_, rest} 1n+i1 1n+r1: mat_at_drop_row(rest, i1, r1, c)

def mat_at_drop_col(+M: V.QMat(), +j: Nat, +r: Nat, +c: Nat) ->
  {Mat.mat_at(mat_drop_col(M, j), r, c) == Mat.mat_at(M, r, skip_idx(j, c)) : B.Q}:
  match M r:
    case Nil{} _: {==}
    case Con{+row, _} 0n: qvec_at_drop_at(row, j, c)
    case Con{_, rest} 1n+r1: mat_at_drop_col(rest, j, r1, c)

def mat_at_minor(+M: V.QMat(), +i: Nat, +j: Nat, +r: Nat, +c: Nat) ->
  {Mat.mat_at(mat_minor(M, i, j), r, c) == Mat.mat_at(M, skip_idx(i, r), skip_idx(j, c)) : B.Q}:
  Equal.trans(B.Q,
    Mat.mat_at(mat_drop_col(mat_drop_row(M, i), j), r, c),
    Mat.mat_at(mat_drop_row(M, i), r, skip_idx(j, c)),
    Mat.mat_at(M, skip_idx(i, r), skip_idx(j, c)),
    mat_at_drop_col(mat_drop_row(M, i), j, r, c),
    mat_at_drop_row(M, i, r, skip_idx(j, c)))

type MinorTransEnv is Data:
  MkMinorTransEnv{r1: Nat, c1: Nat, A: V.QMat(), ha: Mat.mat_shape(1n+r1, 1n+c1, A),
    i: Nat, j: Nat, hi: N.NatLt(i, 1n+r1), hj: N.NatLt(j, 1n+c1)}

def MinorTransEnv.r1(+e: MinorTransEnv) -> Nat:
  match e:
    case MkMinorTransEnv{r1, _, _, _, _, _, _, _}: r1

def MinorTransEnv.c1(+e: MinorTransEnv) -> Nat:
  match e:
    case MkMinorTransEnv{_, c1, _, _, _, _, _, _}: c1

def MinorTransEnv.lhs(+e: MinorTransEnv) -> V.QMat():
  match e:
    case MkMinorTransEnv{_, c1, A, _, i, j, _, _}: mat_minor(Mat.mat_transpose(1n+c1, A), j, i)

def MinorTransEnv.rhs(+e: MinorTransEnv) -> V.QMat():
  match e:
    case MkMinorTransEnv{_, c1, A, _, i, j, _, _}: Mat.mat_transpose(c1, mat_minor(A, i, j))

def mat_minor_transpose.entry(+e: MinorTransEnv, +r: Nat, +c: Nat,
  _: N.NatLt(r, MinorTransEnv.c1(e)), _: N.NatLt(c, MinorTransEnv.r1(e))) ->
  B.Q.eq(Mat.mat_at(MinorTransEnv.lhs(e), r, c), Mat.mat_at(MinorTransEnv.rhs(e), r, c)):
  match e:
    case MkMinorTransEnv{r1, c1, A, ha, i, j, hi, hj}:
      +hm = mat_shape_minor(r1, c1, A, i, j, ha, hi, hj)
      q_eq_of_eq(Mat.mat_at(mat_minor(Mat.mat_transpose(1n+c1, A), j, i), r, c),
        Mat.mat_at(Mat.mat_transpose(c1, mat_minor(A, i, j)), r, c),
        Equal.trans(B.Q,
          Mat.mat_at(mat_minor(Mat.mat_transpose(1n+c1, A), j, i), r, c),
          Mat.mat_at(A, skip_idx(i, c), skip_idx(j, r)),
          Mat.mat_at(Mat.mat_transpose(c1, mat_minor(A, i, j)), r, c),
          Equal.trans(B.Q,
            Mat.mat_at(mat_minor(Mat.mat_transpose(1n+c1, A), j, i), r, c),
            Mat.mat_at(Mat.mat_transpose(1n+c1, A), skip_idx(j, r), skip_idx(i, c)),
            Mat.mat_at(A, skip_idx(i, c), skip_idx(j, r)),
            mat_at_minor(Mat.mat_transpose(1n+c1, A), j, i, r, c),
            Mat.mat_at_transpose(1n+c1, A, mat_shape_all_len(1n+r1, 1n+c1, A, ha), skip_idx(j, r), skip_idx(i, c))),
          Equal.trans(B.Q,
            Mat.mat_at(A, skip_idx(i, c), skip_idx(j, r)),
            Mat.mat_at(mat_minor(A, i, j), c, r),
            Mat.mat_at(Mat.mat_transpose(c1, mat_minor(A, i, j)), r, c),
            Equal.sym(B.Q, Mat.mat_at(mat_minor(A, i, j), c, r), Mat.mat_at(A, skip_idx(i, c), skip_idx(j, r)),
              mat_at_minor(A, i, j, c, r)),
            Equal.sym(B.Q, Mat.mat_at(Mat.mat_transpose(c1, mat_minor(A, i, j)), r, c),
              Mat.mat_at(mat_minor(A, i, j), c, r),
              Mat.mat_at_transpose(c1, mat_minor(A, i, j), mat_shape_all_len(r1, c1, mat_minor(A, i, j), hm), r, c)))))

def mat_minor_transpose(+r1: Nat, +c1: Nat, +A: V.QMat(), +ha: Mat.mat_shape(1n+r1, 1n+c1, A),
  +i: Nat, +j: Nat, +hi: N.NatLt(i, 1n+r1), +hj: N.NatLt(j, 1n+c1)) ->
  Mat.mat_eq(mat_minor(Mat.mat_transpose(1n+c1, A), j, i), Mat.mat_transpose(c1, mat_minor(A, i, j))):
  mat_eq_of_at_lt(~MinorTransEnv, ~MinorTransEnv.c1, ~MinorTransEnv.r1, ~MinorTransEnv.lhs, ~MinorTransEnv.rhs,
    ~mat_minor_transpose.entry,
    MkMinorTransEnv{r1, c1, A, ha, i, j, hi, hj},
    mat_shape_minor(c1, r1, Mat.mat_transpose(1n+c1, A), j, i, Mat.mat_shape_transpose(1n+r1, 1n+c1, A, ha), hj, hi),
    Mat.mat_shape_transpose(r1, c1, mat_minor(A, i, j), mat_shape_minor(r1, c1, A, i, j, ha, hi, hj)))

# Double-drop commutation: dropping column `a` then `a+b` == dropping column `1+a+b` then `a`.
def qvec_drop_at_drop_at(+v: V.QVec(), +a: Nat, +b: Nat) ->
  {qvec_drop_at(qvec_drop_at(v, a), Nat.add(a, b)) == qvec_drop_at(qvec_drop_at(v, 1n+Nat.add(a, b)), a) : V.QVec()}:
  match v a:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{+x, +xs} 1n+a1:
      Equal.cong(V.QVec(), V.QVec(), t => Con{x, t},
        qvec_drop_at(qvec_drop_at(xs, a1), Nat.add(a1, b)),
        qvec_drop_at(qvec_drop_at(xs, 1n+Nat.add(a1, b)), a1),
        qvec_drop_at_drop_at(xs, a1, b))

def mat_drop_col_drop_col(+M: V.QMat(), +a: Nat, +b: Nat) ->
  {mat_drop_col(mat_drop_col(M, a), Nat.add(a, b)) == mat_drop_col(mat_drop_col(M, 1n+Nat.add(a, b)), a) : V.QMat()}:
  match M:
    case Nil{}: {==}
    case Con{+row, +rest}:
      Equal.trans(V.QMat(),
        Con{qvec_drop_at(qvec_drop_at(row, a), Nat.add(a, b)), mat_drop_col(mat_drop_col(rest, a), Nat.add(a, b))},
        Con{qvec_drop_at(qvec_drop_at(row, 1n+Nat.add(a, b)), a), mat_drop_col(mat_drop_col(rest, a), Nat.add(a, b))},
        Con{qvec_drop_at(qvec_drop_at(row, 1n+Nat.add(a, b)), a), mat_drop_col(mat_drop_col(rest, 1n+Nat.add(a, b)), a)},
        Equal.cong(V.QVec(), V.QMat(), t => Con{t, mat_drop_col(mat_drop_col(rest, a), Nat.add(a, b))},
          qvec_drop_at(qvec_drop_at(row, a), Nat.add(a, b)),
          qvec_drop_at(qvec_drop_at(row, 1n+Nat.add(a, b)), a),
          qvec_drop_at_drop_at(row, a, b)),
        Equal.cong(V.QMat(), V.QMat(), t => Con{qvec_drop_at(qvec_drop_at(row, 1n+Nat.add(a, b)), a), t},
          mat_drop_col(mat_drop_col(rest, a), Nat.add(a, b)),
          mat_drop_col(mat_drop_col(rest, 1n+Nat.add(a, b)), a),
          mat_drop_col_drop_col(rest, a, b)))

def skip_idx_lt(+a: Nat, +d: Nat) -> {skip_idx(1n+Nat.add(a, d), a) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+a1: Equal.cong(Nat, Nat, t => 1n+t, skip_idx(1n+Nat.add(a1, d), a1), a1, skip_idx_lt(a1, d))

def skip_idx_ge(+a: Nat, +d: Nat) -> {skip_idx(a, Nat.add(a, d)) == 1n+Nat.add(a, d) : Nat}:
  match a:
    case 0n: {==}
    case 1n+a1: Equal.cong(Nat, Nat, t => 1n+t, skip_idx(a1, Nat.add(a1, d)), 1n+Nat.add(a1, d), skip_idx_ge(a1, d))

# --- 2b. Determinant Congruence & Identity Determinant ---

def mat_det_eq_n(+n: Nat, +M: V.QMat(), h: Mat.mat_shape(n, n, M)) -> {mat_det(M) == mat_det_n(n, M) : B.Q}:
  Equal.cong(Nat, B.Q, t => mat_det_n(t, M), mat_rows(M), n, mat_shape_rows(n, n, M, h))

def mat_det_go_congr(+n: Nat, +rem: Nat, +j: Nat, +A: V.QMat(), +B: V.QMat(), +h: Mat.mat_eq(A, B)) ->
  B.Q.eq(mat_det_go(n, rem, j, A), mat_det_go(n, rem, j, B)):
  match n rem:
    case 0n _: B.Q.eq_refl(B.Q.one())
    case 1n+_ 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m 1n+r1:
      B.Q.add_congr(
        B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(A, 0n, j), mat_det_go(m, m, 0n, mat_minor(A, 0n, j)))),
        B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(B, 0n, j), mat_det_go(m, m, 0n, mat_minor(B, 0n, j)))),
        mat_det_go(1n+m, r1, 1n+j, A), mat_det_go(1n+m, r1, 1n+j, B),
        B.Q.mul_congr_r(alt_sign(j),
          B.Q.mul(Mat.mat_at(A, 0n, j), mat_det_go(m, m, 0n, mat_minor(A, 0n, j))),
          B.Q.mul(Mat.mat_at(B, 0n, j), mat_det_go(m, m, 0n, mat_minor(B, 0n, j))),
          B.Q.mul_congr(Mat.mat_at(A, 0n, j), Mat.mat_at(B, 0n, j),
            mat_det_go(m, m, 0n, mat_minor(A, 0n, j)), mat_det_go(m, m, 0n, mat_minor(B, 0n, j)),
            Mat.mat_at_eq_of_eq(A, B, h, 0n, j),
            mat_det_go_congr(m, m, 0n, mat_minor(A, 0n, j), mat_minor(B, 0n, j), mat_minor_congr(A, B, h, 0n, j)))),
        mat_det_go_congr(1n+m, r1, 1n+j, A, B, h))

def mat_det_n_congr(+n: Nat, +A: V.QMat(), +B: V.QMat(), +h: Mat.mat_eq(A, B)) ->
  B.Q.eq(mat_det_n(n, A), mat_det_n(n, B)):
  mat_det_go_congr(n, n, 0n, A, B, h)

def mat_det_congr(+A: V.QMat(), +B: V.QMat(), +h: Mat.mat_eq(A, B)) ->
  B.Q.eq(mat_det(A), mat_det(B)):
  B.Q.eq_trans(mat_det_n(mat_rows(A), A), mat_det_n(mat_rows(B), A), mat_det_n(mat_rows(B), B),
    q_eq_of_eq(mat_det_n(mat_rows(A), A), mat_det_n(mat_rows(B), A),
      Equal.cong(Nat, B.Q, t => mat_det_n(t, A), mat_rows(A), mat_rows(B), mat_eq_rows(A, B, h))),
    mat_det_n_congr(mat_rows(B), A, B, h))

def mat_drop_col0_id_go(+m: Nat, +rem: Nat, +idx: Nat) ->
  {mat_drop_col(Mat.mat_id.go(1n+m, rem, 1n+idx), 0n) == Mat.mat_id.go(m, rem, idx) : V.QMat()}:
  match rem:
    case 0n: {==}
    case 1n+r1:
      Equal.cong(V.QMat(), V.QMat(), t => Con{Mat.qvec_basis(m, idx), t},
        mat_drop_col(Mat.mat_id.go(1n+m, r1, 1n+(1n+idx)), 0n),
        Mat.mat_id.go(m, r1, 1n+idx),
        mat_drop_col0_id_go(m, r1, 1n+idx))

def mat_minor_id_00(+m: Nat) -> {mat_minor(Mat.mat_id(1n+m), 0n, 0n) == Mat.mat_id(m) : V.QMat()}:
  mat_drop_col0_id_go(m, m, 0n)

def mat_det_go_id_tail(+m: Nat, +rem: Nat, +j: Nat) ->
  B.Q.eq(mat_det_go(1n+m, rem, 1n+j, Mat.mat_id(1n+m)), B.Q.zero()):
  match rem:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+r1:
      +hz = q_eq_of_eq(V.qvec_at(V.qvec_zero(m), j), B.Q.zero(), qvec_at_zero(m, j))
      +hterm0 = B.Q.eq_trans(
        B.Q.mul(alt_sign(1n+j), B.Q.mul(V.qvec_at(V.qvec_zero(m), j), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 1n+j)))),
        B.Q.mul(alt_sign(1n+j), B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(alt_sign(1n+j),
          B.Q.mul(V.qvec_at(V.qvec_zero(m), j), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 1n+j))), B.Q.zero(),
          B.Q.eq_trans(B.Q.mul(V.qvec_at(V.qvec_zero(m), j), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 1n+j))),
            B.Q.mul(B.Q.zero(), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 1n+j))), B.Q.zero(),
            B.Q.mul_congr(V.qvec_at(V.qvec_zero(m), j), B.Q.zero(),
              mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 1n+j)), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 1n+j)),
              hz, B.Q.eq_refl(mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 1n+j)))),
            B.Q.mul_zero_l(mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 1n+j))))),
        B.Q.mul_zero_r(alt_sign(1n+j)))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(1n+j), B.Q.mul(V.qvec_at(V.qvec_zero(m), j), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 1n+j)))),
          mat_det_go(1n+m, r1, 1n+(1n+j), Mat.mat_id(1n+m))),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(
          B.Q.mul(alt_sign(1n+j), B.Q.mul(V.qvec_at(V.qvec_zero(m), j), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 1n+j)))),
          B.Q.zero(), mat_det_go(1n+m, r1, 1n+(1n+j), Mat.mat_id(1n+m)), B.Q.zero(),
          hterm0, mat_det_go_id_tail(m, r1, 1n+j)),
        B.Q.add_zero_r(B.Q.zero()))

def mat_det_n_id(+n: Nat) -> B.Q.eq(mat_det_n(n, Mat.mat_id(n)), B.Q.one()):
  match n:
    case 0n: B.Q.eq_refl(B.Q.one())
    case 1n+m:
      +hmin = q_eq_of_eq(mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n)), mat_det_n(m, Mat.mat_id(m)),
        Equal.cong(V.QMat(), B.Q, t => mat_det_n(m, t), mat_minor(Mat.mat_id(1n+m), 0n, 0n), Mat.mat_id(m), mat_minor_id_00(m)))
      +hhead = B.Q.eq_trans(
        B.Q.mul(B.Q.one(), B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n)))),
        mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n)), B.Q.one(),
        B.Q.eq_trans(
          B.Q.mul(B.Q.one(), B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n)))),
          B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n))),
          mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n)),
          B.Q.mul_one_l(B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n)))),
          B.Q.mul_one_l(mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n)))),
        B.Q.eq_trans(mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n)), mat_det_n(m, Mat.mat_id(m)), B.Q.one(),
          hmin, mat_det_n_id(m)))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(B.Q.one(), B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n)))),
          mat_det_go(1n+m, m, 1n, Mat.mat_id(1n+m))),
        B.Q.add(B.Q.one(), B.Q.zero()), B.Q.one(),
        B.Q.add_congr(
          B.Q.mul(B.Q.one(), B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(Mat.mat_id(1n+m), 0n, 0n)))), B.Q.one(),
          mat_det_go(1n+m, m, 1n, Mat.mat_id(1n+m)), B.Q.zero(),
          hhead, mat_det_go_id_tail(m, m, 0n)),
        B.Q.add_zero_r(B.Q.one()))

def mat_det_id(+n: Nat) -> B.Q.eq(mat_det(Mat.mat_id(n)), B.Q.one()):
  B.Q.eq_trans(mat_det(Mat.mat_id(n)), mat_det_n(n, Mat.mat_id(n)), B.Q.one(),
    q_eq_of_eq(mat_det(Mat.mat_id(n)), mat_det_n(n, Mat.mat_id(n)), mat_det_eq_n(n, Mat.mat_id(n), Mat.mat_shape_id(n))),
    mat_det_n_id(n))

# ----------------------------------------------------------------------------
# 3. Multilinear Alternating Laws (Zero Row, Scale, Swap, Dup, Row Addition)
# ----------------------------------------------------------------------------

def mat_set_row(M: V.QMat(), +i: Nat, +r: V.QVec()) -> V.QMat():
  match M i:
    case Nil{} _: Nil{}
    case Con{_, rest} 0n: Con{r, rest}
    case Con{row, rest} 1n+i1: Con{row, mat_set_row(rest, i1, r)}

def mat_scale_row(+M: V.QMat(), +i: Nat, +c: B.Q) -> V.QMat():
  mat_set_row(M, i, V.qvec_scale(c, mat_row(M, i)))

def mat_add_row_mul(+M: V.QMat(), +i: Nat, +j: Nat, +c: B.Q) -> V.QMat():
  mat_set_row(M, i, V.qvec_add(mat_row(M, i), V.qvec_scale(c, mat_row(M, j))))

def mat_swap_adj.go(+i: Nat, M: V.QMat()) -> V.QMat():
  match i M:
    case 0n Nil{}: Nil{}
    case 0n Con{r0, Nil{}}: Con{r0, Nil{}}
    case 0n Con{r0, Con{r1, rest}}: Con{r1, Con{r0, rest}}
    case 1n+_ Nil{}: Nil{}
    case 1n+i1 Con{r0, rest}: Con{r0, mat_swap_adj.go(i1, rest)}

def mat_swap_adj(M: V.QMat(), +i: Nat) -> V.QMat():
  mat_swap_adj.go(i, M)

def mat_swap_rows(+M: V.QMat(), +i: Nat, +j: Nat) -> V.QMat():
  mat_set_row(mat_set_row(M, i, mat_row(M, j)), j, mat_row(M, i))

def mat_set_row_rows(+M: V.QMat(), +i: Nat, +r: V.QVec()) -> {mat_rows(mat_set_row(M, i, r)) == mat_rows(M) : Nat}:
  match M i:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{_, rest} 1n+i1:
      Equal.cong(Nat, Nat, t => 1n+t, mat_rows(mat_set_row(rest, i1, r)), mat_rows(rest), mat_set_row_rows(rest, i1, r))

def mat_set_row_all_len(+c: Nat, +M: V.QMat(), +i: Nat, +r: V.QVec(),
  hr: {V.qvec_len(r) == c : Nat}, hall: V.AllLen(c, M)) -> V.AllLen(c, mat_set_row(M, i, r)):
  match M i hall:
    case Nil{} _ _: Unit{}
    case Con{_, _} 0n B.AndIntro{_, ht}: B.AndIntro{hr, ht}
    case Con{_, rest} 1n+i1 B.AndIntro{h0, ht}: B.AndIntro{h0, mat_set_row_all_len(c, rest, i1, r, hr, ht)}

def mat_shape_set_row(+rows: Nat, +c: Nat, +M: V.QMat(), +i: Nat, +r: V.QVec(),
  h: Mat.mat_shape(rows, c, M), hr: {V.qvec_len(r) == c : Nat}) -> Mat.mat_shape(rows, c, mat_set_row(M, i, r)):
  match h:
    case B.AndIntro{hl, hall}:
      B.AndIntro{Equal.trans(Nat, mat_rows(mat_set_row(M, i, r)), mat_rows(M), rows, mat_set_row_rows(M, i, r), hl),
        mat_set_row_all_len(c, M, i, r, hr, hall)}

def mat_set_row_self(+M: V.QMat(), +i: Nat) -> {mat_set_row(M, i, mat_row(M, i)) == M : V.QMat()}:
  match M i:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{+row, rest} 1n+i1:
      Equal.cong(V.QMat(), V.QMat(), t => Con{row, t}, mat_set_row(rest, i1, mat_row(rest, i1)), rest, mat_set_row_self(rest, i1))

def mat_row_set_row_eq(+rows: Nat, +M: V.QMat(), +i: Nat, +r: V.QVec(),
  hm: {mat_rows(M) == rows : Nat}, hi: N.NatLt(i, rows)) -> {mat_row(mat_set_row(M, i, r), i) == r : V.QVec()}:
  match rows M i hm hi:
    case 0n _ _ _ h0: B.Empty.elim({mat_row(mat_set_row(M, i, r), i) == r : V.QVec()}, nat_lt_zero(i, h0))
    case 1n+r1 Nil{} _ h0 _: B.Empty.elim({Nil{} == r : V.QVec()}, N.nat_zero_ne_succ(r1, h0))
    case 1n+_ Con{_, _} 0n _ _: {==}
    case 1n+r1 Con{_, rest} 1n+i1 h1 hi1:
      mat_row_set_row_eq(r1, rest, i1, r, N.nat_succ_inj(mat_rows(rest), r1, h1), V.nat_lt_succ_inj(i1, r1, hi1))

def mat_row_set_row_ne(+M: V.QMat(), +i: Nat, +k: Nat, +r: V.QVec(), hne: B.Not({i == k : Nat})) ->
  {mat_row(mat_set_row(M, i, r), k) == mat_row(M, k) : V.QVec()}:
  match M i k:
    case Nil{} _ _: {==}
    case Con{_, _} 0n 0n: B.Empty.elim({r == mat_row(M, 0n) : V.QVec()}, hne({==}))
    case Con{_, _} 0n 1n+_: {==}
    case Con{_, _} 1n+_ 0n: {==}
    case Con{_, rest} 1n+i1 1n+k1:
      mat_row_set_row_ne(rest, i1, k1, r, he => hne(Equal.cong(Nat, Nat, t => 1n+t, i1, k1, he)))

def mat_at_set_row_eq(+rows: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +r: V.QVec(),
  hm: {mat_rows(M) == rows : Nat}, hi: N.NatLt(i, rows)) ->
  {Mat.mat_at(mat_set_row(M, i, r), i, j) == V.qvec_at(r, j) : B.Q}:
  Equal.trans(B.Q, Mat.mat_at(mat_set_row(M, i, r), i, j), V.qvec_at(mat_row(mat_set_row(M, i, r), i), j), V.qvec_at(r, j),
    mat_at_eq_row_at(mat_set_row(M, i, r), i, j),
    Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, j), mat_row(mat_set_row(M, i, r), i), r, mat_row_set_row_eq(rows, M, i, r, hm, hi)))

def mat_at_set_row_ne(+M: V.QMat(), +i: Nat, +k: Nat, +j: Nat, +r: V.QVec(), hne: B.Not({i == k : Nat})) ->
  {Mat.mat_at(mat_set_row(M, i, r), k, j) == Mat.mat_at(M, k, j) : B.Q}:
  Equal.trans(B.Q, Mat.mat_at(mat_set_row(M, i, r), k, j), V.qvec_at(mat_row(mat_set_row(M, i, r), k), j), Mat.mat_at(M, k, j),
    mat_at_eq_row_at(mat_set_row(M, i, r), k, j),
    Equal.trans(B.Q, V.qvec_at(mat_row(mat_set_row(M, i, r), k), j), V.qvec_at(mat_row(M, k), j), Mat.mat_at(M, k, j),
      Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, j), mat_row(mat_set_row(M, i, r), k), mat_row(M, k),
        mat_row_set_row_ne(M, i, k, r, hne)),
      Equal.sym(B.Q, Mat.mat_at(M, k, j), V.qvec_at(mat_row(M, k), j), mat_at_eq_row_at(M, k, j))))

def mat_drop_col_set_row(+M: V.QMat(), +i: Nat, +r: V.QVec(), +j: Nat) ->
  {mat_drop_col(mat_set_row(M, i, r), j) == mat_set_row(mat_drop_col(M, j), i, qvec_drop_at(r, j)) : V.QMat()}:
  match M i:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{+row, rest} 1n+i1:
      Equal.cong(V.QMat(), V.QMat(), t => Con{qvec_drop_at(row, j), t},
        mat_drop_col(mat_set_row(rest, i1, r), j),
        mat_set_row(mat_drop_col(rest, j), i1, qvec_drop_at(r, j)),
        mat_drop_col_set_row(rest, i1, r, j))

def mat_minor_set_row_0(+M: V.QMat(), +r: V.QVec(), +j: Nat) ->
  {mat_minor(mat_set_row(M, 0n, r), 0n, j) == mat_minor(M, 0n, j) : V.QMat()}:
  match M:
    case Nil{}: {==}
    case Con{_, _}: {==}

def mat_minor_set_row_succ(+M: V.QMat(), +i1: Nat, +r: V.QVec(), +j: Nat) ->
  {mat_minor(mat_set_row(M, 1n+i1, r), 0n, j) == mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(r, j)) : V.QMat()}:
  match M:
    case Nil{}: {==}
    case Con{_, rest}: mat_drop_col_set_row(rest, i1, r, j)

def qvec_at_all_zero(+v: V.QVec(), hz: V.AllZero(v), +j: Nat) -> B.Q.eq(V.qvec_at(v, j), B.Q.zero()):
  match v hz j:
    case Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case Con{_, _} B.AndIntro{hx, _} 0n: hx
    case Con{_, xs} B.AndIntro{_, hr} 1n+j1: qvec_at_all_zero(xs, hr, j1)

def qvec_drop_at_all_zero(+v: V.QVec(), hz: V.AllZero(v), +j: Nat) -> V.AllZero(qvec_drop_at(v, j)):
  match v hz j:
    case Nil{} _ _: Unit{}
    case Con{_, _} B.AndIntro{_, hr} 0n: hr
    case Con{_, xs} B.AndIntro{hx, hr} 1n+j1: B.AndIntro{hx, qvec_drop_at_all_zero(xs, hr, j1)}

def qvec_drop_at_scale(+c: B.Q, +v: V.QVec(), +j: Nat) ->
  {qvec_drop_at(V.qvec_scale(c, v), j) == V.qvec_scale(c, qvec_drop_at(v, j)) : V.QVec()}:
  match v j:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{+x, xs} 1n+j1:
      Equal.cong(V.QVec(), V.QVec(), t => Con{B.Q.mul(c, x), t},
        qvec_drop_at(V.qvec_scale(c, xs), j1), V.qvec_scale(c, qvec_drop_at(xs, j1)),
        qvec_drop_at_scale(c, xs, j1))

def qvec_drop_at_add(+u: V.QVec(), +v: V.QVec(), hlen: {V.qvec_len(u) == V.qvec_len(v) : Nat}, +j: Nat) ->
  {qvec_drop_at(V.qvec_add(u, v), j) == V.qvec_add(qvec_drop_at(u, j), qvec_drop_at(v, j)) : V.QVec()}:
  match u v hlen j:
    case Nil{} Nil{} _ _: {==}
    case Nil{} Con{_, ys} h0 _: B.Empty.elim({Nil{} == Nil{} : V.QVec()}, N.nat_zero_ne_succ(V.qvec_len(ys), h0))
    case Con{_, xs} Nil{} h0 _: B.Empty.elim({Nil{} == V.qvec_add(qvec_drop_at(u, j), Nil{}) : V.QVec()}, N.nat_succ_ne_zero(V.qvec_len(xs), h0))
    case Con{_, _} Con{_, _} _ 0n: {==}
    case Con{+x, xs} Con{+y, ys} h1 1n+j1:
      Equal.cong(V.QVec(), V.QVec(), t => Con{B.Q.add(x, y), t},
        qvec_drop_at(V.qvec_add(xs, ys), j1), V.qvec_add(qvec_drop_at(xs, j1), qvec_drop_at(ys, j1)),
        qvec_drop_at_add(xs, ys, N.nat_succ_inj(V.qvec_len(xs), V.qvec_len(ys), h1), j1))

def qvec_at_add(+u: V.QVec(), +v: V.QVec(), hlen: {V.qvec_len(u) == V.qvec_len(v) : Nat}, +j: Nat) ->
  B.Q.eq(V.qvec_at(V.qvec_add(u, v), j), B.Q.add(V.qvec_at(u, j), V.qvec_at(v, j))):
  match u v hlen j:
    case Nil{} Nil{} _ _: B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case Nil{} Con{_, ys} h0 _: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.add(B.Q.zero(), V.qvec_at(v, j))), N.nat_zero_ne_succ(V.qvec_len(ys), h0))
    case Con{_, xs} Nil{} h0 _: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.add(V.qvec_at(u, j), B.Q.zero())), N.nat_succ_ne_zero(V.qvec_len(xs), h0))
    case Con{+x, _} Con{+y, _} _ 0n: B.Q.eq_refl(B.Q.add(x, y))
    case Con{_, xs} Con{_, ys} h1 1n+j1:
      qvec_at_add(xs, ys, N.nat_succ_inj(V.qvec_len(xs), V.qvec_len(ys), h1), j1)

# --- 3a. Zero-Row Law (`mat_det_zero_row`) ---

def mat_det_go_zero_row(+n: Nat, +rem: Nat, +j: Nat, +M: V.QMat(), +i: Nat, +r: V.QVec(),
  +hm: {mat_rows(M) == n : Nat}, +hi: N.NatLt(i, n), +hz: V.AllZero(r)) ->
  B.Q.eq(mat_det_go(n, rem, j, mat_set_row(M, i, r)), B.Q.zero()):
  match n rem i hi:
    case 0n _ _ h0: B.Empty.elim(B.Q.eq(B.Q.one(), B.Q.zero()), nat_lt_zero(i, h0))
    case 1n+_ 0n _ _: B.Q.eq_refl(B.Q.zero())
    case 1n+m 1n+r1 0n _:
      +ha0 = B.Q.eq_trans(Mat.mat_at(mat_set_row(M, 0n, r), 0n, j), V.qvec_at(r, j), B.Q.zero(),
        q_eq_of_eq(Mat.mat_at(mat_set_row(M, 0n, r), 0n, j), V.qvec_at(r, j),
          mat_at_set_row_eq(1n+m, M, 0n, j, r, hm, nat_lt_zero_succ(m))),
        qvec_at_all_zero(r, hz, j))
      +hmin = mat_det_n(m, mat_minor(mat_set_row(M, 0n, r), 0n, j))
      +hterm0 = B.Q.eq_trans(
        B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, r), 0n, j), hmin)),
        B.Q.mul(alt_sign(j), B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, r), 0n, j), hmin), B.Q.zero(),
          B.Q.eq_trans(B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, r), 0n, j), hmin), B.Q.mul(B.Q.zero(), hmin), B.Q.zero(),
            B.Q.mul_congr(Mat.mat_at(mat_set_row(M, 0n, r), 0n, j), B.Q.zero(), hmin, hmin, ha0, B.Q.eq_refl(hmin)),
            B.Q.mul_zero_l(hmin))),
        B.Q.mul_zero_r(alt_sign(j)))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, r), 0n, j), hmin)),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 0n, r))),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, r), 0n, j), hmin)), B.Q.zero(),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 0n, r)), B.Q.zero(),
          hterm0, mat_det_go_zero_row(1n+m, r1, 1n+j, M, 0n, r, hm, nat_lt_zero_succ(m), hz)),
        B.Q.add_zero_r(B.Q.zero()))
    case 1n+m 1n+r1 1n+i1 hi1:
      +hmin_rows = Equal.trans(Nat, mat_rows(mat_minor(M, 0n, j)), mat_rows(mat_drop_row(M, 0n)), m,
        mat_drop_col_rows(mat_drop_row(M, 0n), j), mat_drop_row_len(m, M, 0n, hm, nat_lt_zero_succ(m)))
      +hmin_eq = q_eq_of_eq(
        mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j)),
        mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(r, j))),
        Equal.cong(V.QMat(), B.Q, t => mat_det_go(m, m, 0n, t),
          mat_minor(mat_set_row(M, 1n+i1, r), 0n, j),
          mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(r, j)),
          mat_minor_set_row_succ(M, i1, r, j)))
      +hmin0 = B.Q.eq_trans(
        mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j)),
        mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(r, j))),
        B.Q.zero(), hmin_eq,
        mat_det_go_zero_row(m, m, 0n, mat_minor(M, 0n, j), i1, qvec_drop_at(r, j),
          hmin_rows, V.nat_lt_succ_inj(i1, m, hi1), qvec_drop_at_all_zero(r, hz, j)))
      +a0 = Mat.mat_at(mat_set_row(M, 1n+i1, r), 0n, j)
      +hterm0 = B.Q.eq_trans(
        B.Q.mul(alt_sign(j), B.Q.mul(a0, mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j)))),
        B.Q.mul(alt_sign(j), B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(alt_sign(j), B.Q.mul(a0, mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j))), B.Q.zero(),
          B.Q.eq_trans(B.Q.mul(a0, mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j))),
            B.Q.mul(a0, B.Q.zero()), B.Q.zero(),
            B.Q.mul_congr_r(a0, mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j)), B.Q.zero(), hmin0),
            B.Q.mul_zero_r(a0))),
        B.Q.mul_zero_r(alt_sign(j)))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(a0, mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j)))),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 1n+i1, r))),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(
          B.Q.mul(alt_sign(j), B.Q.mul(a0, mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j)))), B.Q.zero(),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 1n+i1, r)), B.Q.zero(),
          hterm0, mat_det_go_zero_row(1n+m, r1, 1n+j, M, 1n+i1, r, hm, hi1, hz)),
        B.Q.add_zero_r(B.Q.zero()))

def mat_det_zero_row(+n: Nat, +M: V.QMat(), +i: Nat,
  +hshape: Mat.mat_shape(n, n, M), +hi: N.NatLt(i, n), +hz: V.AllZero(mat_row(M, i))) ->
  B.Q.eq(mat_det(M), B.Q.zero()):
  +hm = mat_shape_rows(n, n, M, hshape)
  B.Q.eq_trans(mat_det(M), mat_det_n(n, mat_set_row(M, i, mat_row(M, i))), B.Q.zero(),
    q_eq_of_eq(mat_det(M), mat_det_n(n, mat_set_row(M, i, mat_row(M, i))),
      Equal.trans(B.Q, mat_det(M), mat_det_n(n, M), mat_det_n(n, mat_set_row(M, i, mat_row(M, i))),
        mat_det_eq_n(n, M, hshape),
        Equal.cong(V.QMat(), B.Q, t => mat_det_n(n, t), M, mat_set_row(M, i, mat_row(M, i)),
          Equal.sym(V.QMat(), mat_set_row(M, i, mat_row(M, i)), M, mat_set_row_self(M, i))))),
    mat_det_go_zero_row(n, n, 0n, M, i, mat_row(M, i), hm, hi, hz))

# --- 3b. Row Scaling & Full-Matrix Scaling (`mat_det_scale_row`, `mat_det_scale_all`) ---

def mat_det_go_scale_row(+n: Nat, +rem: Nat, +j: Nat, +M: V.QMat(), +i: Nat, +r: V.QVec(), +c: B.Q,
  +hm: {mat_rows(M) == n : Nat}, +hi: N.NatLt(i, n)) ->
  B.Q.eq(mat_det_go(n, rem, j, mat_set_row(M, i, V.qvec_scale(c, r))),
         B.Q.mul(c, mat_det_go(n, rem, j, mat_set_row(M, i, r)))):
  match n rem i hi:
    case 0n _ _ h0: B.Empty.elim(B.Q.eq(B.Q.one(), B.Q.mul(c, B.Q.one())), nat_lt_zero(i, h0))
    case 1n+_ 0n _ _: B.Q.eq_sym(B.Q.mul(c, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(c))
    case 1n+m 1n+r1 0n _:
      +dmin = mat_det_n(m, mat_minor(M, 0n, j))
      +hm1 = Equal.cong(V.QMat(), B.Q, t => mat_det_n(m, t),
        mat_minor(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j), mat_minor(M, 0n, j),
        mat_minor_set_row_0(M, V.qvec_scale(c, r), j))
      +hm2 = Equal.cong(V.QMat(), B.Q, t => mat_det_n(m, t),
        mat_minor(mat_set_row(M, 0n, r), 0n, j), mat_minor(M, 0n, j),
        mat_minor_set_row_0(M, r, j))
      +hs = B.Q.eq_trans(
        Mat.mat_at(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j),
        V.qvec_at(V.qvec_scale(c, r), j),
        B.Q.mul(c, Mat.mat_at(mat_set_row(M, 0n, r), 0n, j)),
        q_eq_of_eq(Mat.mat_at(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j), V.qvec_at(V.qvec_scale(c, r), j),
          mat_at_set_row_eq(1n+m, M, 0n, j, V.qvec_scale(c, r), hm, nat_lt_zero_succ(m))),
        B.Q.eq_trans(V.qvec_at(V.qvec_scale(c, r), j), B.Q.mul(c, V.qvec_at(r, j)),
          B.Q.mul(c, Mat.mat_at(mat_set_row(M, 0n, r), 0n, j)),
          qvec_at_scale(c, r, j),
          B.Q.mul_congr_r(c, V.qvec_at(r, j), Mat.mat_at(mat_set_row(M, 0n, r), 0n, j),
            q_eq_of_eq(V.qvec_at(r, j), Mat.mat_at(mat_set_row(M, 0n, r), 0n, j),
              Equal.sym(B.Q, Mat.mat_at(mat_set_row(M, 0n, r), 0n, j), V.qvec_at(r, j),
                mat_at_set_row_eq(1n+m, M, 0n, j, r, hm, nat_lt_zero_succ(m)))))))
      +a0 = Mat.mat_at(mat_set_row(M, 0n, r), 0n, j)
      +env = {Con{alt_sign(j), Con{c, Con{a0, Con{dmin, Nil{}}}}} : R.QEnv()}
      +hre = R.Ring.q_eq(env,
        R.QMul{R.QV{0}, R.QMul{R.QMul{R.QV{1}, R.QV{2}}, R.QV{3}}},
        R.QMul{R.QV{1}, R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{3}}}}, {==})
      +hhead = B.Q.eq_trans(
        B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j),
          mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j)))),
        B.Q.mul(alt_sign(j), B.Q.mul(B.Q.mul(c, a0), dmin)),
        B.Q.mul(c, B.Q.mul(alt_sign(j), B.Q.mul(a0, mat_det_n(m, mat_minor(mat_set_row(M, 0n, r), 0n, j))))),
        B.Q.mul_congr_r(alt_sign(j),
          B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j),
            mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j))),
          B.Q.mul(B.Q.mul(c, a0), dmin),
          B.Q.mul_congr(Mat.mat_at(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j), B.Q.mul(c, a0),
            mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j)), dmin,
            hs, q_eq_of_eq(mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j)), dmin, hm1))),
        B.Q.eq_trans(
          B.Q.mul(alt_sign(j), B.Q.mul(B.Q.mul(c, a0), dmin)),
          B.Q.mul(c, B.Q.mul(alt_sign(j), B.Q.mul(a0, dmin))),
          B.Q.mul(c, B.Q.mul(alt_sign(j), B.Q.mul(a0, mat_det_n(m, mat_minor(mat_set_row(M, 0n, r), 0n, j))))),
          hre,
          B.Q.mul_congr_r(c, B.Q.mul(alt_sign(j), B.Q.mul(a0, dmin)),
            B.Q.mul(alt_sign(j), B.Q.mul(a0, mat_det_n(m, mat_minor(mat_set_row(M, 0n, r), 0n, j)))),
            B.Q.mul_congr_r(alt_sign(j), B.Q.mul(a0, dmin),
              B.Q.mul(a0, mat_det_n(m, mat_minor(mat_set_row(M, 0n, r), 0n, j))),
              B.Q.mul_congr_r(a0, dmin, mat_det_n(m, mat_minor(mat_set_row(M, 0n, r), 0n, j)),
                q_eq_of_eq(dmin, mat_det_n(m, mat_minor(mat_set_row(M, 0n, r), 0n, j)),
                  Equal.sym(B.Q, mat_det_n(m, mat_minor(mat_set_row(M, 0n, r), 0n, j)), dmin, hm2)))))))
      +htail = mat_det_go_scale_row(1n+m, r1, 1n+j, M, 0n, r, c, hm, nat_lt_zero_succ(m))
      +t0 = B.Q.mul(alt_sign(j), B.Q.mul(a0, mat_det_n(m, mat_minor(mat_set_row(M, 0n, r), 0n, j))))
      +t1 = mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 0n, r))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j),
          mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j)))),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 0n, V.qvec_scale(c, r)))),
        B.Q.add(B.Q.mul(c, t0), B.Q.mul(c, t1)), B.Q.mul(c, B.Q.add(t0, t1)),
        B.Q.add_congr(
          B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j),
            mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_scale(c, r)), 0n, j)))), B.Q.mul(c, t0),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 0n, V.qvec_scale(c, r))), B.Q.mul(c, t1), hhead, htail),
        B.Q.eq_sym(B.Q.mul(c, B.Q.add(t0, t1)), B.Q.add(B.Q.mul(c, t0), B.Q.mul(c, t1)), B.Q.mul_add(c, t0, t1)))
    case 1n+m 1n+r1 1n+i1 hi1:
      +hmin_rows = Equal.trans(Nat, mat_rows(mat_minor(M, 0n, j)), mat_rows(mat_drop_row(M, 0n)), m,
        mat_drop_col_rows(mat_drop_row(M, 0n), j), mat_drop_row_len(m, M, 0n, hm, nat_lt_zero_succ(m)))
      +hmin_s = Equal.trans(V.QMat(),
        mat_minor(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j),
        mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(V.qvec_scale(c, r), j)),
        mat_set_row(mat_minor(M, 0n, j), i1, V.qvec_scale(c, qvec_drop_at(r, j))),
        mat_minor_set_row_succ(M, i1, V.qvec_scale(c, r), j),
        Equal.cong(V.QVec(), V.QMat(), t => mat_set_row(mat_minor(M, 0n, j), i1, t),
          qvec_drop_at(V.qvec_scale(c, r), j), V.qvec_scale(c, qvec_drop_at(r, j)), qvec_drop_at_scale(c, r, j)))
      +hmin_r = mat_minor_set_row_succ(M, i1, r, j)
      +hmin_eq = B.Q.eq_trans(
        mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j)),
        mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, V.qvec_scale(c, qvec_drop_at(r, j)))),
        B.Q.mul(c, mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j))),
        q_eq_of_eq(mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j)),
          mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, V.qvec_scale(c, qvec_drop_at(r, j)))),
          Equal.cong(V.QMat(), B.Q, t => mat_det_go(m, m, 0n, t),
            mat_minor(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j),
            mat_set_row(mat_minor(M, 0n, j), i1, V.qvec_scale(c, qvec_drop_at(r, j))), hmin_s)),
        B.Q.eq_trans(
          mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, V.qvec_scale(c, qvec_drop_at(r, j)))),
          B.Q.mul(c, mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(r, j)))),
          B.Q.mul(c, mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j))),
          mat_det_go_scale_row(m, m, 0n, mat_minor(M, 0n, j), i1, qvec_drop_at(r, j), c,
            hmin_rows, V.nat_lt_succ_inj(i1, m, hi1)),
          B.Q.mul_congr_r(c,
            mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(r, j))),
            mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j)),
            q_eq_of_eq(mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(r, j))),
              mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j)),
              Equal.cong(V.QMat(), B.Q, t => mat_det_go(m, m, 0n, t),
                mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(r, j)),
                mat_minor(mat_set_row(M, 1n+i1, r), 0n, j),
                Equal.sym(V.QMat(), mat_minor(mat_set_row(M, 1n+i1, r), 0n, j),
                  mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(r, j)), hmin_r))))))
      +ha0 = q_eq_of_eq(
        Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j),
        Mat.mat_at(mat_set_row(M, 1n+i1, r), 0n, j),
        Equal.trans(B.Q,
          Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j), Mat.mat_at(M, 0n, j),
          Mat.mat_at(mat_set_row(M, 1n+i1, r), 0n, j),
          mat_at_set_row_ne(M, 1n+i1, 0n, j, V.qvec_scale(c, r), h => N.nat_succ_ne_zero(i1, h)),
          Equal.sym(B.Q, Mat.mat_at(mat_set_row(M, 1n+i1, r), 0n, j), Mat.mat_at(M, 0n, j),
            mat_at_set_row_ne(M, 1n+i1, 0n, j, r, h => N.nat_succ_ne_zero(i1, h)))))
      +a0 = Mat.mat_at(mat_set_row(M, 1n+i1, r), 0n, j)
      +d0 = mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, r), 0n, j))
      +env = {Con{alt_sign(j), Con{a0, Con{c, Con{d0, Nil{}}}}} : R.QEnv()}
      +hre = R.Ring.q_eq(env,
        R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QMul{R.QV{2}, R.QV{3}}}},
        R.QMul{R.QV{2}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{3}}}}, {==})
      +hhead = B.Q.eq_trans(
        B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j),
          mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j)))),
        B.Q.mul(alt_sign(j), B.Q.mul(a0, B.Q.mul(c, d0))),
        B.Q.mul(c, B.Q.mul(alt_sign(j), B.Q.mul(a0, d0))),
        B.Q.mul_congr_r(alt_sign(j),
          B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j),
            mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j))),
          B.Q.mul(a0, B.Q.mul(c, d0)),
          B.Q.mul_congr(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j), a0,
            mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j)), B.Q.mul(c, d0),
            ha0, hmin_eq)),
        hre)
      +htail = mat_det_go_scale_row(1n+m, r1, 1n+j, M, 1n+i1, r, c, hm, hi1)
      +t0 = B.Q.mul(alt_sign(j), B.Q.mul(a0, d0))
      +t1 = mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 1n+i1, r))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j),
          mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j)))),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 1n+i1, V.qvec_scale(c, r)))),
        B.Q.add(B.Q.mul(c, t0), B.Q.mul(c, t1)), B.Q.mul(c, B.Q.add(t0, t1)),
        B.Q.add_congr(
          B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j),
            mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_scale(c, r)), 0n, j)))), B.Q.mul(c, t0),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 1n+i1, V.qvec_scale(c, r))), B.Q.mul(c, t1), hhead, htail),
        B.Q.eq_sym(B.Q.mul(c, B.Q.add(t0, t1)), B.Q.add(B.Q.mul(c, t0), B.Q.mul(c, t1)), B.Q.mul_add(c, t0, t1)))

def mat_det_scale_row(+n: Nat, +M: V.QMat(), +i: Nat, +c: B.Q,
  +hshape: Mat.mat_shape(n, n, M), +hi: N.NatLt(i, n)) ->
  B.Q.eq(mat_det(mat_scale_row(M, i, c)), B.Q.mul(c, mat_det(M))):
  +hm = mat_shape_rows(n, n, M, hshape)
  +hrm = Equal.trans(Nat, mat_rows(mat_scale_row(M, i, c)), mat_rows(M), n,
    mat_set_row_rows(M, i, V.qvec_scale(c, mat_row(M, i))), hm)
  B.Q.eq_trans(mat_det(mat_scale_row(M, i, c)), mat_det_n(n, mat_scale_row(M, i, c)), B.Q.mul(c, mat_det(M)),
    q_eq_of_eq(mat_det(mat_scale_row(M, i, c)), mat_det_n(n, mat_scale_row(M, i, c)),
      Equal.cong(Nat, B.Q, t => mat_det_n(t, mat_scale_row(M, i, c)), mat_rows(mat_scale_row(M, i, c)), n, hrm)),
    B.Q.eq_trans(mat_det_n(n, mat_scale_row(M, i, c)),
      B.Q.mul(c, mat_det_n(n, mat_set_row(M, i, mat_row(M, i)))), B.Q.mul(c, mat_det(M)),
      mat_det_go_scale_row(n, n, 0n, M, i, mat_row(M, i), c, hm, hi),
      B.Q.mul_congr_r(c, mat_det_n(n, mat_set_row(M, i, mat_row(M, i))), mat_det(M),
        q_eq_of_eq(mat_det_n(n, mat_set_row(M, i, mat_row(M, i))), mat_det(M),
          Equal.trans(B.Q, mat_det_n(n, mat_set_row(M, i, mat_row(M, i))), mat_det_n(n, M), mat_det(M),
            Equal.cong(V.QMat(), B.Q, t => mat_det_n(n, t), mat_set_row(M, i, mat_row(M, i)), M, mat_set_row_self(M, i)),
            Equal.sym(B.Q, mat_det(M), mat_det_n(n, M), mat_det_eq_n(n, M, hshape)))))))

# Full-matrix scaling: `det(c * M) = c^n * det(M)`.
def mat_drop_row_scale(+c: B.Q, +M: V.QMat(), +i: Nat) ->
  {mat_drop_row(mat_scale(c, M), i) == mat_scale(c, mat_drop_row(M, i)) : V.QMat()}:
  match M i:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{+row, rest} 1n+i1:
      Equal.cong(V.QMat(), V.QMat(), t => Con{V.qvec_scale(c, row), t},
        mat_drop_row(mat_scale(c, rest), i1), mat_scale(c, mat_drop_row(rest, i1)),
        mat_drop_row_scale(c, rest, i1))

def mat_drop_col_scale(+c: B.Q, +M: V.QMat(), +j: Nat) ->
  {mat_drop_col(mat_scale(c, M), j) == mat_scale(c, mat_drop_col(M, j)) : V.QMat()}:
  match M:
    case Nil{}: {==}
    case Con{+row, rest}:
      Equal.trans(V.QMat(),
        Con{qvec_drop_at(V.qvec_scale(c, row), j), mat_drop_col(mat_scale(c, rest), j)},
        Con{V.qvec_scale(c, qvec_drop_at(row, j)), mat_drop_col(mat_scale(c, rest), j)},
        Con{V.qvec_scale(c, qvec_drop_at(row, j)), mat_scale(c, mat_drop_col(rest, j))},
        Equal.cong(V.QVec(), V.QMat(), t => Con{t, mat_drop_col(mat_scale(c, rest), j)},
          qvec_drop_at(V.qvec_scale(c, row), j), V.qvec_scale(c, qvec_drop_at(row, j)), qvec_drop_at_scale(c, row, j)),
        Equal.cong(V.QMat(), V.QMat(), t => Con{V.qvec_scale(c, qvec_drop_at(row, j)), t},
          mat_drop_col(mat_scale(c, rest), j), mat_scale(c, mat_drop_col(rest, j)), mat_drop_col_scale(c, rest, j)))

def mat_minor_scale(+c: B.Q, +M: V.QMat(), +i: Nat, +j: Nat) ->
  {mat_minor(mat_scale(c, M), i, j) == mat_scale(c, mat_minor(M, i, j)) : V.QMat()}:
  Equal.trans(V.QMat(),
    mat_drop_col(mat_drop_row(mat_scale(c, M), i), j),
    mat_drop_col(mat_scale(c, mat_drop_row(M, i)), j),
    mat_scale(c, mat_drop_col(mat_drop_row(M, i), j)),
    Equal.cong(V.QMat(), V.QMat(), t => mat_drop_col(t, j),
      mat_drop_row(mat_scale(c, M), i), mat_scale(c, mat_drop_row(M, i)), mat_drop_row_scale(c, M, i)),
    mat_drop_col_scale(c, mat_drop_row(M, i), j))

def mat_det_go_scale_all(+n: Nat, +rem: Nat, +j: Nat, +c: B.Q, +M: V.QMat()) ->
  B.Q.eq(mat_det_go(n, rem, j, mat_scale(c, M)), B.Q.mul(Mat.q_pow(c, n), mat_det_go(n, rem, j, M))):
  match n rem:
    case 0n _: B.Q.eq_sym(B.Q.mul(B.Q.one(), B.Q.one()), B.Q.one(), B.Q.mul_one_l(B.Q.one()))
    case 1n+m 0n: B.Q.eq_sym(B.Q.mul(Mat.q_pow(c, 1n+m), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(Mat.q_pow(c, 1n+m)))
    case 1n+m 1n+r1:
      +a0 = Mat.mat_at(M, 0n, j)
      +d0 = mat_det_go(m, m, 0n, mat_minor(M, 0n, j))
      +pm = Mat.q_pow(c, m)
      +hmin = B.Q.eq_trans(
        mat_det_go(m, m, 0n, mat_minor(mat_scale(c, M), 0n, j)),
        mat_det_go(m, m, 0n, mat_scale(c, mat_minor(M, 0n, j))),
        B.Q.mul(pm, d0),
        q_eq_of_eq(mat_det_go(m, m, 0n, mat_minor(mat_scale(c, M), 0n, j)),
          mat_det_go(m, m, 0n, mat_scale(c, mat_minor(M, 0n, j))),
          Equal.cong(V.QMat(), B.Q, t => mat_det_go(m, m, 0n, t),
            mat_minor(mat_scale(c, M), 0n, j), mat_scale(c, mat_minor(M, 0n, j)), mat_minor_scale(c, M, 0n, j))),
        mat_det_go_scale_all(m, m, 0n, c, mat_minor(M, 0n, j)))
      +env = {Con{alt_sign(j), Con{c, Con{a0, Con{pm, Con{d0, Nil{}}}}}} : R.QEnv()}
      +hre = R.Ring.q_eq(env,
        R.QMul{R.QV{0}, R.QMul{R.QMul{R.QV{1}, R.QV{2}}, R.QMul{R.QV{3}, R.QV{4}}}},
        R.QMul{R.QMul{R.QV{1}, R.QV{3}}, R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{4}}}}, {==})
      +hhead = B.Q.eq_trans(
        B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_scale(c, M), 0n, j),
          mat_det_go(m, m, 0n, mat_minor(mat_scale(c, M), 0n, j)))),
        B.Q.mul(alt_sign(j), B.Q.mul(B.Q.mul(c, a0), B.Q.mul(pm, d0))),
        B.Q.mul(B.Q.mul(c, pm), B.Q.mul(alt_sign(j), B.Q.mul(a0, d0))),
        B.Q.mul_congr_r(alt_sign(j),
          B.Q.mul(Mat.mat_at(mat_scale(c, M), 0n, j), mat_det_go(m, m, 0n, mat_minor(mat_scale(c, M), 0n, j))),
          B.Q.mul(B.Q.mul(c, a0), B.Q.mul(pm, d0)),
          B.Q.mul_congr(Mat.mat_at(mat_scale(c, M), 0n, j), B.Q.mul(c, a0),
            mat_det_go(m, m, 0n, mat_minor(mat_scale(c, M), 0n, j)), B.Q.mul(pm, d0),
            mat_at_scale(c, M, 0n, j), hmin)),
        hre)
      +htail = mat_det_go_scale_all(1n+m, r1, 1n+j, c, M)
      +t0 = B.Q.mul(alt_sign(j), B.Q.mul(a0, d0))
      +t1 = mat_det_go(1n+m, r1, 1n+j, M)
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_scale(c, M), 0n, j),
          mat_det_go(m, m, 0n, mat_minor(mat_scale(c, M), 0n, j)))),
          mat_det_go(1n+m, r1, 1n+j, mat_scale(c, M))),
        B.Q.add(B.Q.mul(B.Q.mul(c, pm), t0), B.Q.mul(B.Q.mul(c, pm), t1)),
        B.Q.mul(B.Q.mul(c, pm), B.Q.add(t0, t1)),
        B.Q.add_congr(
          B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_scale(c, M), 0n, j),
            mat_det_go(m, m, 0n, mat_minor(mat_scale(c, M), 0n, j)))), B.Q.mul(B.Q.mul(c, pm), t0),
          mat_det_go(1n+m, r1, 1n+j, mat_scale(c, M)), B.Q.mul(B.Q.mul(c, pm), t1), hhead, htail),
        B.Q.eq_sym(B.Q.mul(B.Q.mul(c, pm), B.Q.add(t0, t1)),
          B.Q.add(B.Q.mul(B.Q.mul(c, pm), t0), B.Q.mul(B.Q.mul(c, pm), t1)),
          B.Q.mul_add(B.Q.mul(c, pm), t0, t1)))

def mat_det_scale_all(+n: Nat, +c: B.Q, +M: V.QMat(), +hshape: Mat.mat_shape(n, n, M)) ->
  B.Q.eq(mat_det(mat_scale(c, M)), B.Q.mul(Mat.q_pow(c, n), mat_det(M))):
  +hs = mat_shape_scale(n, n, c, M, hshape)
  B.Q.eq_trans(mat_det(mat_scale(c, M)), mat_det_n(n, mat_scale(c, M)), B.Q.mul(Mat.q_pow(c, n), mat_det(M)),
    q_eq_of_eq(mat_det(mat_scale(c, M)), mat_det_n(n, mat_scale(c, M)), mat_det_eq_n(n, mat_scale(c, M), hs)),
    B.Q.eq_trans(mat_det_n(n, mat_scale(c, M)), B.Q.mul(Mat.q_pow(c, n), mat_det_n(n, M)), B.Q.mul(Mat.q_pow(c, n), mat_det(M)),
      mat_det_go_scale_all(n, n, 0n, c, M),
      B.Q.mul_congr_r(Mat.q_pow(c, n), mat_det_n(n, M), mat_det(M),
        q_eq_of_eq(mat_det_n(n, M), mat_det(M), Equal.sym(B.Q, mat_det(M), mat_det_n(n, M), mat_det_eq_n(n, M, hshape))))))

# --- 3c. Row Additivity (`mat_det_row_add`) ---

def qvec_drop_at_len_eq(+u: V.QVec(), +v: V.QVec(), hlen: {V.qvec_len(u) == V.qvec_len(v) : Nat}, +j: Nat) ->
  {V.qvec_len(qvec_drop_at(u, j)) == V.qvec_len(qvec_drop_at(v, j)) : Nat}:
  match u v hlen j:
    case Nil{} Nil{} _ _: {==}
    case Nil{} Con{_, ys} h0 _: B.Empty.elim({0n == V.qvec_len(qvec_drop_at(v, j)) : Nat}, N.nat_zero_ne_succ(V.qvec_len(ys), h0))
    case Con{_, xs} Nil{} h0 _: B.Empty.elim({V.qvec_len(qvec_drop_at(u, j)) == 0n : Nat}, N.nat_succ_ne_zero(V.qvec_len(xs), h0))
    case Con{_, xs} Con{_, ys} h1 0n: N.nat_succ_inj(V.qvec_len(xs), V.qvec_len(ys), h1)
    case Con{_, xs} Con{_, ys} h1 1n+j1:
      Equal.cong(Nat, Nat, t => 1n+t, V.qvec_len(qvec_drop_at(xs, j1)), V.qvec_len(qvec_drop_at(ys, j1)),
        qvec_drop_at_len_eq(xs, ys, N.nat_succ_inj(V.qvec_len(xs), V.qvec_len(ys), h1), j1))

def mat_det_go_row_add(+n: Nat, +rem: Nat, +j: Nat, +M: V.QMat(), +i: Nat, +u: V.QVec(), +v: V.QVec(),
  +hm: {mat_rows(M) == n : Nat}, +hi: N.NatLt(i, n), +huv: {V.qvec_len(u) == V.qvec_len(v) : Nat}) ->
  B.Q.eq(mat_det_go(n, rem, j, mat_set_row(M, i, V.qvec_add(u, v))),
         B.Q.add(mat_det_go(n, rem, j, mat_set_row(M, i, u)), mat_det_go(n, rem, j, mat_set_row(M, i, v)))):
  match n rem i hi:
    case 0n _ _ h0: B.Empty.elim(B.Q.eq(B.Q.one(), B.Q.add(B.Q.one(), B.Q.one())), nat_lt_zero(i, h0))
    case 1n+_ 0n _ _: B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case 1n+m 1n+r1 0n _:
      +dmin = mat_det_n(m, mat_minor(M, 0n, j))
      +hmuv = Equal.cong(V.QMat(), B.Q, t => mat_det_n(m, t),
        mat_minor(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j), mat_minor(M, 0n, j),
        mat_minor_set_row_0(M, V.qvec_add(u, v), j))
      +hmu = Equal.cong(V.QMat(), B.Q, t => mat_det_n(m, t),
        mat_minor(mat_set_row(M, 0n, u), 0n, j), mat_minor(M, 0n, j), mat_minor_set_row_0(M, u, j))
      +hmv = Equal.cong(V.QMat(), B.Q, t => mat_det_n(m, t),
        mat_minor(mat_set_row(M, 0n, v), 0n, j), mat_minor(M, 0n, j), mat_minor_set_row_0(M, v, j))
      +au = Mat.mat_at(mat_set_row(M, 0n, u), 0n, j)
      +av = Mat.mat_at(mat_set_row(M, 0n, v), 0n, j)
      +ha_eq = B.Q.eq_trans(
        Mat.mat_at(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j),
        V.qvec_at(V.qvec_add(u, v), j),
        B.Q.add(au, av),
        q_eq_of_eq(Mat.mat_at(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j), V.qvec_at(V.qvec_add(u, v), j),
          mat_at_set_row_eq(1n+m, M, 0n, j, V.qvec_add(u, v), hm, nat_lt_zero_succ(m))),
        B.Q.eq_trans(V.qvec_at(V.qvec_add(u, v), j), B.Q.add(V.qvec_at(u, j), V.qvec_at(v, j)), B.Q.add(au, av),
          qvec_at_add(u, v, huv, j),
          B.Q.add_congr(V.qvec_at(u, j), au, V.qvec_at(v, j), av,
            q_eq_of_eq(V.qvec_at(u, j), au, Equal.sym(B.Q, au, V.qvec_at(u, j), mat_at_set_row_eq(1n+m, M, 0n, j, u, hm, nat_lt_zero_succ(m)))),
            q_eq_of_eq(V.qvec_at(v, j), av, Equal.sym(B.Q, av, V.qvec_at(v, j), mat_at_set_row_eq(1n+m, M, 0n, j, v, hm, nat_lt_zero_succ(m)))))))
      +env = {Con{alt_sign(j), Con{au, Con{av, Con{dmin, Nil{}}}}} : R.QEnv()}
      +hdist = R.Ring.q_eq(env,
        R.QMul{R.QV{0}, R.QMul{R.QAdd{R.QV{1}, R.QV{2}}, R.QV{3}}},
        R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{3}}}, R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{3}}}}, {==})
      +tu = B.Q.mul(alt_sign(j), B.Q.mul(au, mat_det_n(m, mat_minor(mat_set_row(M, 0n, u), 0n, j))))
      +tv = B.Q.mul(alt_sign(j), B.Q.mul(av, mat_det_n(m, mat_minor(mat_set_row(M, 0n, v), 0n, j))))
      +hhead = B.Q.eq_trans(
        B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j),
          mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j)))),
        B.Q.mul(alt_sign(j), B.Q.mul(B.Q.add(au, av), dmin)),
        B.Q.add(tu, tv),
        B.Q.mul_congr_r(alt_sign(j),
          B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j),
            mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j))),
          B.Q.mul(B.Q.add(au, av), dmin),
          B.Q.mul_congr(Mat.mat_at(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j), B.Q.add(au, av),
            mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j)), dmin,
            ha_eq, q_eq_of_eq(mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j)), dmin, hmuv))),
        B.Q.eq_trans(
          B.Q.mul(alt_sign(j), B.Q.mul(B.Q.add(au, av), dmin)),
          B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(au, dmin)), B.Q.mul(alt_sign(j), B.Q.mul(av, dmin))),
          B.Q.add(tu, tv), hdist,
          B.Q.add_congr(
            B.Q.mul(alt_sign(j), B.Q.mul(au, dmin)), tu,
            B.Q.mul(alt_sign(j), B.Q.mul(av, dmin)), tv,
            B.Q.mul_congr_r(alt_sign(j), B.Q.mul(au, dmin), B.Q.mul(au, mat_det_n(m, mat_minor(mat_set_row(M, 0n, u), 0n, j))),
              B.Q.mul_congr_r(au, dmin, mat_det_n(m, mat_minor(mat_set_row(M, 0n, u), 0n, j)),
                q_eq_of_eq(dmin, mat_det_n(m, mat_minor(mat_set_row(M, 0n, u), 0n, j)),
                  Equal.sym(B.Q, mat_det_n(m, mat_minor(mat_set_row(M, 0n, u), 0n, j)), dmin, hmu)))),
            B.Q.mul_congr_r(alt_sign(j), B.Q.mul(av, dmin), B.Q.mul(av, mat_det_n(m, mat_minor(mat_set_row(M, 0n, v), 0n, j))),
              B.Q.mul_congr_r(av, dmin, mat_det_n(m, mat_minor(mat_set_row(M, 0n, v), 0n, j)),
                q_eq_of_eq(dmin, mat_det_n(m, mat_minor(mat_set_row(M, 0n, v), 0n, j)),
                  Equal.sym(B.Q, mat_det_n(m, mat_minor(mat_set_row(M, 0n, v), 0n, j)), dmin, hmv)))))))
      +htail = mat_det_go_row_add(1n+m, r1, 1n+j, M, 0n, u, v, hm, nat_lt_zero_succ(m), huv)
      +ru = mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 0n, u))
      +rv = mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 0n, v))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j),
          mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j)))),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 0n, V.qvec_add(u, v)))),
        B.Q.add(B.Q.add(tu, tv), B.Q.add(ru, rv)), B.Q.add(B.Q.add(tu, ru), B.Q.add(tv, rv)),
        B.Q.add_congr(
          B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j),
            mat_det_n(m, mat_minor(mat_set_row(M, 0n, V.qvec_add(u, v)), 0n, j)))), B.Q.add(tu, tv),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 0n, V.qvec_add(u, v))), B.Q.add(ru, rv), hhead, htail),
        B.Q.add4(tu, tv, ru, rv))
    case 1n+m 1n+r1 1n+i1 hi1:
      +hmin_rows = Equal.trans(Nat, mat_rows(mat_minor(M, 0n, j)), mat_rows(mat_drop_row(M, 0n)), m,
        mat_drop_col_rows(mat_drop_row(M, 0n), j), mat_drop_row_len(m, M, 0n, hm, nat_lt_zero_succ(m)))
      +hduv = Equal.trans(Nat, V.qvec_len(qvec_drop_at(u, j)), V.qvec_len(qvec_drop_at(u, j)), V.qvec_len(qvec_drop_at(v, j)),
        {==}, qvec_drop_at_len_eq(u, v, huv, j))
      +hmin_a = Equal.trans(V.QMat(),
        mat_minor(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j),
        mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(V.qvec_add(u, v), j)),
        mat_set_row(mat_minor(M, 0n, j), i1, V.qvec_add(qvec_drop_at(u, j), qvec_drop_at(v, j))),
        mat_minor_set_row_succ(M, i1, V.qvec_add(u, v), j),
        Equal.cong(V.QVec(), V.QMat(), t => mat_set_row(mat_minor(M, 0n, j), i1, t),
          qvec_drop_at(V.qvec_add(u, v), j), V.qvec_add(qvec_drop_at(u, j), qvec_drop_at(v, j)),
          qvec_drop_at_add(u, v, huv, j)))
      +du = mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, u), 0n, j))
      +dv = mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, v), 0n, j))
      +hmin_eq = B.Q.eq_trans(
        mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j)),
        mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, V.qvec_add(qvec_drop_at(u, j), qvec_drop_at(v, j)))),
        B.Q.add(du, dv),
        q_eq_of_eq(mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j)),
          mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, V.qvec_add(qvec_drop_at(u, j), qvec_drop_at(v, j)))),
          Equal.cong(V.QMat(), B.Q, t => mat_det_go(m, m, 0n, t),
            mat_minor(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j),
            mat_set_row(mat_minor(M, 0n, j), i1, V.qvec_add(qvec_drop_at(u, j), qvec_drop_at(v, j))), hmin_a)),
        B.Q.eq_trans(
          mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, V.qvec_add(qvec_drop_at(u, j), qvec_drop_at(v, j)))),
          B.Q.add(mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(u, j))),
                  mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(v, j)))),
          B.Q.add(du, dv),
          mat_det_go_row_add(m, m, 0n, mat_minor(M, 0n, j), i1, qvec_drop_at(u, j), qvec_drop_at(v, j),
            hmin_rows, V.nat_lt_succ_inj(i1, m, hi1), hduv),
          B.Q.add_congr(
            mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(u, j))), du,
            mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(v, j))), dv,
            q_eq_of_eq(mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(u, j))), du,
              Equal.cong(V.QMat(), B.Q, t => mat_det_go(m, m, 0n, t),
                mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(u, j)),
                mat_minor(mat_set_row(M, 1n+i1, u), 0n, j),
                Equal.sym(V.QMat(), mat_minor(mat_set_row(M, 1n+i1, u), 0n, j),
                  mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(u, j)), mat_minor_set_row_succ(M, i1, u, j)))),
            q_eq_of_eq(mat_det_go(m, m, 0n, mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(v, j))), dv,
              Equal.cong(V.QMat(), B.Q, t => mat_det_go(m, m, 0n, t),
                mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(v, j)),
                mat_minor(mat_set_row(M, 1n+i1, v), 0n, j),
                Equal.sym(V.QMat(), mat_minor(mat_set_row(M, 1n+i1, v), 0n, j),
                  mat_set_row(mat_minor(M, 0n, j), i1, qvec_drop_at(v, j)), mat_minor_set_row_succ(M, i1, v, j)))))))
      +a0 = Mat.mat_at(M, 0n, j)
      +huv0 = q_eq_of_eq(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j), a0,
        mat_at_set_row_ne(M, 1n+i1, 0n, j, V.qvec_add(u, v), h => N.nat_succ_ne_zero(i1, h)))
      +hu0 = q_eq_of_eq(a0, Mat.mat_at(mat_set_row(M, 1n+i1, u), 0n, j),
        Equal.sym(B.Q, Mat.mat_at(mat_set_row(M, 1n+i1, u), 0n, j), a0,
          mat_at_set_row_ne(M, 1n+i1, 0n, j, u, h => N.nat_succ_ne_zero(i1, h))))
      +hv0 = q_eq_of_eq(a0, Mat.mat_at(mat_set_row(M, 1n+i1, v), 0n, j),
        Equal.sym(B.Q, Mat.mat_at(mat_set_row(M, 1n+i1, v), 0n, j), a0,
          mat_at_set_row_ne(M, 1n+i1, 0n, j, v, h => N.nat_succ_ne_zero(i1, h))))
      +env = {Con{alt_sign(j), Con{a0, Con{du, Con{dv, Nil{}}}}} : R.QEnv()}
      +hdist = R.Ring.q_eq(env,
        R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QAdd{R.QV{2}, R.QV{3}}}},
        R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{3}}}}, {==})
      +tu = B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, u), 0n, j), du))
      +tv = B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, v), 0n, j), dv))
      +hhead = B.Q.eq_trans(
        B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j),
          mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j)))),
        B.Q.mul(alt_sign(j), B.Q.mul(a0, B.Q.add(du, dv))),
        B.Q.add(tu, tv),
        B.Q.mul_congr_r(alt_sign(j),
          B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j),
            mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j))),
          B.Q.mul(a0, B.Q.add(du, dv)),
          B.Q.mul_congr(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j), a0,
            mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j)), B.Q.add(du, dv),
            huv0, hmin_eq)),
        B.Q.eq_trans(
          B.Q.mul(alt_sign(j), B.Q.mul(a0, B.Q.add(du, dv))),
          B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(a0, du)), B.Q.mul(alt_sign(j), B.Q.mul(a0, dv))),
          B.Q.add(tu, tv), hdist,
          B.Q.add_congr(
            B.Q.mul(alt_sign(j), B.Q.mul(a0, du)), tu,
            B.Q.mul(alt_sign(j), B.Q.mul(a0, dv)), tv,
            B.Q.mul_congr_r(alt_sign(j), B.Q.mul(a0, du), B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, u), 0n, j), du),
              B.Q.mul_congr(a0, Mat.mat_at(mat_set_row(M, 1n+i1, u), 0n, j), du, du, hu0, B.Q.eq_refl(du))),
            B.Q.mul_congr_r(alt_sign(j), B.Q.mul(a0, dv), B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, v), 0n, j), dv),
              B.Q.mul_congr(a0, Mat.mat_at(mat_set_row(M, 1n+i1, v), 0n, j), dv, dv, hv0, B.Q.eq_refl(dv))))))
      +htail = mat_det_go_row_add(1n+m, r1, 1n+j, M, 1n+i1, u, v, hm, hi1, huv)
      +ru = mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 1n+i1, u))
      +rv = mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 1n+i1, v))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j),
          mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j)))),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 1n+i1, V.qvec_add(u, v)))),
        B.Q.add(B.Q.add(tu, tv), B.Q.add(ru, rv)), B.Q.add(B.Q.add(tu, ru), B.Q.add(tv, rv)),
        B.Q.add_congr(
          B.Q.mul(alt_sign(j), B.Q.mul(Mat.mat_at(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j),
            mat_det_go(m, m, 0n, mat_minor(mat_set_row(M, 1n+i1, V.qvec_add(u, v)), 0n, j)))), B.Q.add(tu, tv),
          mat_det_go(1n+m, r1, 1n+j, mat_set_row(M, 1n+i1, V.qvec_add(u, v))), B.Q.add(ru, rv), hhead, htail),
        B.Q.add4(tu, tv, ru, rv))

# --- 3d. Triangular Double-Sum Split & Row-Swap / Duplicate / Row-Addition Laws ---

def tri_upper(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q, +e: E, +n: Nat, +s: Nat) -> B.Q:
  match n:
    case 0n: B.Q.zero()
    case 1n+m: B.Q.add(V.qsum_i(~E, ~f, e, s, 1n+m, s), tri_upper(~E, ~f, e, m, 1n+s))

def tri_lower(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q, +e: E, +n: Nat, +s: Nat) -> B.Q:
  match n:
    case 0n: B.Q.zero()
    case 1n+m: B.Q.add(V.qsum_j(~E, ~f, e, s, 1n+m, 1n+s), tri_lower(~E, ~f, e, m, 1n+s))

def qsum_ij_peel_col0(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q,
  +e: E, +n1: Nat, +s1: Nat, +m2: Nat, +s2: Nat) ->
  B.Q.eq(
    V.qsum_ij(~E, ~f, e, n1, s1, 1n+m2, s2),
    B.Q.add(V.qsum_j(~E, ~f, e, s2, n1, s1), V.qsum_ij(~E, ~f, e, n1, s1, m2, 1n+s2))):
  match n1:
    case 0n: B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case 1n+r1:
      B.Q.eq_trans(
        B.Q.add(B.Q.add(f(e, s1, s2), V.qsum_i(~E, ~f, e, s1, m2, 1n+s2)),
          V.qsum_ij(~E, ~f, e, r1, 1n+s1, 1n+m2, s2)),
        B.Q.add(B.Q.add(f(e, s1, s2), V.qsum_i(~E, ~f, e, s1, m2, 1n+s2)),
          B.Q.add(V.qsum_j(~E, ~f, e, s2, r1, 1n+s1), V.qsum_ij(~E, ~f, e, r1, 1n+s1, m2, 1n+s2))),
        B.Q.add(B.Q.add(f(e, s1, s2), V.qsum_j(~E, ~f, e, s2, r1, 1n+s1)),
          B.Q.add(V.qsum_i(~E, ~f, e, s1, m2, 1n+s2), V.qsum_ij(~E, ~f, e, r1, 1n+s1, m2, 1n+s2))),
        B.Q.add_congr(
          B.Q.add(f(e, s1, s2), V.qsum_i(~E, ~f, e, s1, m2, 1n+s2)),
          B.Q.add(f(e, s1, s2), V.qsum_i(~E, ~f, e, s1, m2, 1n+s2)),
          V.qsum_ij(~E, ~f, e, r1, 1n+s1, 1n+m2, s2),
          B.Q.add(V.qsum_j(~E, ~f, e, s2, r1, 1n+s1), V.qsum_ij(~E, ~f, e, r1, 1n+s1, m2, 1n+s2)),
          B.Q.eq_refl(B.Q.add(f(e, s1, s2), V.qsum_i(~E, ~f, e, s1, m2, 1n+s2))),
          qsum_ij_peel_col0(~E, ~f, e, r1, 1n+s1, m2, s2)),
        B.Q.add4(f(e, s1, s2), V.qsum_i(~E, ~f, e, s1, m2, 1n+s2),
          V.qsum_j(~E, ~f, e, s2, r1, 1n+s1), V.qsum_ij(~E, ~f, e, r1, 1n+s1, m2, 1n+s2)))

def rect_split_tri(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q, +e: E, +n: Nat, +s: Nat) ->
  B.Q.eq(V.qsum_ij(~E, ~f, e, 1n+n, s, n, s), B.Q.add(tri_lower(~E, ~f, e, n, s), tri_upper(~E, ~f, e, n, s))):
  match n:
    case 0n: B.Q.eq_refl(B.Q.add(B.Q.zero(), B.Q.zero()))
    case 1n+m:
      +a = V.qsum_i(~E, ~f, e, s, 1n+m, s)
      +b = V.qsum_j(~E, ~f, e, s, 1n+m, 1n+s)
      +c = tri_lower(~E, ~f, e, m, 1n+s)
      +d = tri_upper(~E, ~f, e, m, 1n+s)
      +env = {Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()}
      +hre = R.Ring.q_eq(env,
        R.QAdd{R.QV{0}, R.QAdd{R.QV{1}, R.QAdd{R.QV{2}, R.QV{3}}}},
        R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QAdd{R.QV{0}, R.QV{3}}}, {==})
      +h1 = qsum_ij_peel_col0(~E, ~f, e, 1n+m, 1n+s, m, s)
      +h2 = rect_split_tri(~E, ~f, e, m, 1n+s)
      B.Q.eq_trans(
        B.Q.add(a, V.qsum_ij(~E, ~f, e, 1n+m, 1n+s, 1n+m, s)),
        B.Q.add(a, B.Q.add(b, B.Q.add(c, d))),
        B.Q.add(B.Q.add(b, c), B.Q.add(a, d)),
        B.Q.add_congr(a, a,
          V.qsum_ij(~E, ~f, e, 1n+m, 1n+s, 1n+m, s), B.Q.add(b, B.Q.add(c, d)),
          B.Q.eq_refl(a),
          B.Q.eq_trans(
            V.qsum_ij(~E, ~f, e, 1n+m, 1n+s, 1n+m, s),
            B.Q.add(b, V.qsum_ij(~E, ~f, e, 1n+m, 1n+s, m, 1n+s)),
            B.Q.add(b, B.Q.add(c, d)),
            h1,
            B.Q.add_congr(b, b, V.qsum_ij(~E, ~f, e, 1n+m, 1n+s, m, 1n+s), B.Q.add(c, d), B.Q.eq_refl(b), h2))),
        hre)

type DoubleEnv is Data:
  MkDoubleEnv{m: Nat, r0: V.QVec(), r1: V.QVec(), rest: V.QMat()}

def double_term(+e: DoubleEnv, +j: Nat, +k: Nat) -> B.Q:
  match e:
    case MkDoubleEnv{m, r0, r1, rest}:
      B.Q.mul(B.Q.mul(alt_sign(j), alt_sign(k)),
        B.Q.mul(V.qvec_at(r0, j),
          B.Q.mul(V.qvec_at(r1, skip_idx(j, k)), mat_det_n(m, mat_drop_col(mat_drop_col(rest, j), k)))))

def double_inner_eq(+m: Nat, +r0: V.QVec(), +r1: V.QVec(), +rest: V.QMat(), +j: Nat, +rem: Nat, +k: Nat) ->
  B.Q.eq(
    B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r0, j), mat_det_go(1n+m, rem, k, Con{qvec_drop_at(r1, j), mat_drop_col(rest, j)}))),
    V.qsum_i(~DoubleEnv, ~double_term, MkDoubleEnv{m, r0, r1, rest}, j, rem, k)):
  match rem:
    case 0n:
      B.Q.eq_trans(
        B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r0, j), B.Q.zero())),
        B.Q.mul(alt_sign(j), B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(alt_sign(j), B.Q.mul(V.qvec_at(r0, j), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(V.qvec_at(r0, j))),
        B.Q.mul_zero_r(alt_sign(j)))
    case 1n+rem1:
      +sj = alt_sign(j)
      +sk = alt_sign(k)
      +x = V.qvec_at(r0, j)
      +y = V.qvec_at(r1, skip_idx(j, k))
      +D = mat_det_n(m, mat_drop_col(mat_drop_col(rest, j), k))
      +tail_det = mat_det_go(1n+m, rem1, 1n+k, Con{qvec_drop_at(r1, j), mat_drop_col(rest, j)})
      +hy = q_eq_of_eq(V.qvec_at(qvec_drop_at(r1, j), k), y, qvec_at_drop_at(r1, j, k))
      +env = {Con{sj, Con{sk, Con{x, Con{y, Con{D, Con{tail_det, Nil{}}}}}}} : R.QEnv()}
      +hdist = R.Ring.q_eq(env,
        R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QAdd{R.QMul{R.QV{1}, R.QMul{R.QV{3}, R.QV{4}}}, R.QV{5}}}},
        R.QAdd{R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{2}, R.QMul{R.QV{3}, R.QV{4}}}},
               R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{5}}}}, {==})
      +h1 = B.Q.mul_congr_r(sj,
        B.Q.mul(x, B.Q.add(B.Q.mul(sk, B.Q.mul(V.qvec_at(qvec_drop_at(r1, j), k), D)), tail_det)),
        B.Q.mul(x, B.Q.add(B.Q.mul(sk, B.Q.mul(y, D)), tail_det)),
        B.Q.mul_congr_r(x,
          B.Q.add(B.Q.mul(sk, B.Q.mul(V.qvec_at(qvec_drop_at(r1, j), k), D)), tail_det),
          B.Q.add(B.Q.mul(sk, B.Q.mul(y, D)), tail_det),
          B.Q.add_congr(
            B.Q.mul(sk, B.Q.mul(V.qvec_at(qvec_drop_at(r1, j), k), D)), B.Q.mul(sk, B.Q.mul(y, D)),
            tail_det, tail_det,
            B.Q.mul_congr_r(sk, B.Q.mul(V.qvec_at(qvec_drop_at(r1, j), k), D), B.Q.mul(y, D),
              B.Q.mul_congr(V.qvec_at(qvec_drop_at(r1, j), k), y, D, D, hy, B.Q.eq_refl(D))),
            B.Q.eq_refl(tail_det))))
      B.Q.eq_trans(
        B.Q.mul(sj, B.Q.mul(x, B.Q.add(B.Q.mul(sk, B.Q.mul(V.qvec_at(qvec_drop_at(r1, j), k), D)), tail_det))),
        B.Q.add(B.Q.mul(B.Q.mul(sj, sk), B.Q.mul(x, B.Q.mul(y, D))), B.Q.mul(sj, B.Q.mul(x, tail_det))),
        B.Q.add(double_term(MkDoubleEnv{m, r0, r1, rest}, j, k),
          V.qsum_i(~DoubleEnv, ~double_term, MkDoubleEnv{m, r0, r1, rest}, j, rem1, 1n+k)),
        B.Q.eq_trans(
          B.Q.mul(sj, B.Q.mul(x, B.Q.add(B.Q.mul(sk, B.Q.mul(V.qvec_at(qvec_drop_at(r1, j), k), D)), tail_det))),
          B.Q.mul(sj, B.Q.mul(x, B.Q.add(B.Q.mul(sk, B.Q.mul(y, D)), tail_det))),
          B.Q.add(B.Q.mul(B.Q.mul(sj, sk), B.Q.mul(x, B.Q.mul(y, D))), B.Q.mul(sj, B.Q.mul(x, tail_det))),
          h1, hdist),
        B.Q.add_congr(
          B.Q.mul(B.Q.mul(sj, sk), B.Q.mul(x, B.Q.mul(y, D))), double_term(MkDoubleEnv{m, r0, r1, rest}, j, k),
          B.Q.mul(sj, B.Q.mul(x, tail_det)),
          V.qsum_i(~DoubleEnv, ~double_term, MkDoubleEnv{m, r0, r1, rest}, j, rem1, 1n+k),
          B.Q.eq_refl(double_term(MkDoubleEnv{m, r0, r1, rest}, j, k)),
          double_inner_eq(m, r0, r1, rest, j, rem1, 1n+k)))

def double_outer_eq(+m: Nat, +r0: V.QVec(), +r1: V.QVec(), +rest: V.QMat(), +rem: Nat, +j: Nat) ->
  B.Q.eq(
    mat_det_go(2n+m, rem, j, Con{r0, Con{r1, rest}}),
    V.qsum_ij(~DoubleEnv, ~double_term, MkDoubleEnv{m, r0, r1, rest}, rem, j, 1n+m, 0n)):
  match rem:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+rem1:
      B.Q.add_congr(
        B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r0, j), mat_det_n(1n+m, Con{qvec_drop_at(r1, j), mat_drop_col(rest, j)}))),
        V.qsum_i(~DoubleEnv, ~double_term, MkDoubleEnv{m, r0, r1, rest}, j, 1n+m, 0n),
        mat_det_go(2n+m, rem1, 1n+j, Con{r0, Con{r1, rest}}),
        V.qsum_ij(~DoubleEnv, ~double_term, MkDoubleEnv{m, r0, r1, rest}, rem1, 1n+j, 1n+m, 0n),
        double_inner_eq(m, r0, r1, rest, j, 1n+m, 0n),
        double_outer_eq(m, r0, r1, rest, rem1, 1n+j))

def double_term_swap_pt(+m: Nat, +r0: V.QVec(), +r1: V.QVec(), +rest: V.QMat(), +s: Nat, +d: Nat) ->
  B.Q.eq(
    double_term(MkDoubleEnv{m, r0, r1, rest}, 1n+Nat.add(s, d), s),
    B.Q.neg(double_term(MkDoubleEnv{m, r1, r0, rest}, s, Nat.add(s, d)))):
  +sd = Nat.add(s, d)
  +ss = alt_sign(s)
  +ssd = alt_sign(sd)
  +x = V.qvec_at(r0, 1n+sd)
  +y = V.qvec_at(r1, s)
  +D = mat_det_n(m, mat_drop_col(mat_drop_col(rest, s), sd))
  +hy_l = q_eq_of_eq(V.qvec_at(r1, skip_idx(1n+sd, s)), y,
    Equal.cong(Nat, B.Q, t => V.qvec_at(r1, t), skip_idx(1n+sd, s), s, skip_idx_lt(s, d)))
  +hx_r = q_eq_of_eq(V.qvec_at(r0, skip_idx(s, sd)), x,
    Equal.cong(Nat, B.Q, t => V.qvec_at(r0, t), skip_idx(s, sd), 1n+sd, skip_idx_ge(s, d)))
  +hD_l = q_eq_of_eq(mat_det_n(m, mat_drop_col(mat_drop_col(rest, 1n+sd), s)), D,
    Equal.cong(V.QMat(), B.Q, t => mat_det_n(m, t),
      mat_drop_col(mat_drop_col(rest, 1n+sd), s), mat_drop_col(mat_drop_col(rest, s), sd),
      Equal.sym(V.QMat(), mat_drop_col(mat_drop_col(rest, s), sd),
        mat_drop_col(mat_drop_col(rest, 1n+sd), s), mat_drop_col_drop_col(rest, s, d))))
  +env = {Con{ss, Con{ssd, Con{x, Con{y, Con{D, Nil{}}}}}} : R.QEnv()}
  +hpoly = R.Ring.q_eq(env,
    R.QMul{R.QMul{R.QNeg{R.QV{1}}, R.QV{0}}, R.QMul{R.QV{2}, R.QMul{R.QV{3}, R.QV{4}}}},
    R.QNeg{R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{3}, R.QMul{R.QV{2}, R.QV{4}}}}}, {==})
  +hL = B.Q.mul_congr_r(B.Q.mul(B.Q.neg(ssd), ss),
    B.Q.mul(x, B.Q.mul(V.qvec_at(r1, skip_idx(1n+sd, s)), mat_det_n(m, mat_drop_col(mat_drop_col(rest, 1n+sd), s)))),
    B.Q.mul(x, B.Q.mul(y, D)),
    B.Q.mul_congr_r(x,
      B.Q.mul(V.qvec_at(r1, skip_idx(1n+sd, s)), mat_det_n(m, mat_drop_col(mat_drop_col(rest, 1n+sd), s))),
      B.Q.mul(y, D),
      B.Q.mul_congr(V.qvec_at(r1, skip_idx(1n+sd, s)), y,
        mat_det_n(m, mat_drop_col(mat_drop_col(rest, 1n+sd), s)), D, hy_l, hD_l)))
  +hR = B.Q.neg_congr(
    B.Q.mul(B.Q.mul(ss, ssd), B.Q.mul(y, B.Q.mul(x, D))),
    B.Q.mul(B.Q.mul(ss, ssd), B.Q.mul(y, B.Q.mul(V.qvec_at(r0, skip_idx(s, sd)), D))),
    B.Q.mul_congr_r(B.Q.mul(ss, ssd),
      B.Q.mul(y, B.Q.mul(x, D)), B.Q.mul(y, B.Q.mul(V.qvec_at(r0, skip_idx(s, sd)), D)),
      B.Q.mul_congr_r(y, B.Q.mul(x, D), B.Q.mul(V.qvec_at(r0, skip_idx(s, sd)), D),
        B.Q.mul_congr(x, V.qvec_at(r0, skip_idx(s, sd)), D, D, B.Q.eq_sym(V.qvec_at(r0, skip_idx(s, sd)), x, hx_r), B.Q.eq_refl(D)))))
  B.Q.eq_trans(
    double_term(MkDoubleEnv{m, r0, r1, rest}, 1n+sd, s),
    B.Q.mul(B.Q.mul(B.Q.neg(ssd), ss), B.Q.mul(x, B.Q.mul(y, D))),
    B.Q.neg(double_term(MkDoubleEnv{m, r1, r0, rest}, s, sd)),
    hL,
    B.Q.eq_trans(
      B.Q.mul(B.Q.mul(B.Q.neg(ssd), ss), B.Q.mul(x, B.Q.mul(y, D))),
      B.Q.neg(B.Q.mul(B.Q.mul(ss, ssd), B.Q.mul(y, B.Q.mul(x, D)))),
      B.Q.neg(double_term(MkDoubleEnv{m, r1, r0, rest}, s, sd)), hpoly, hR))

def double_col_eq_neg_row(+m: Nat, +r0: V.QVec(), +r1: V.QVec(), +rest: V.QMat(), +s: Nat, +len: Nat, +d: Nat) ->
  B.Q.eq(
    V.qsum_j(~DoubleEnv, ~double_term, MkDoubleEnv{m, r0, r1, rest}, s, len, 1n+Nat.add(s, d)),
    B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, MkDoubleEnv{m, r1, r0, rest}, s, len, Nat.add(s, d)))):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+len1:
      +e1 = {MkDoubleEnv{m, r0, r1, rest} : DoubleEnv}
      +e2 = {MkDoubleEnv{m, r1, r0, rest} : DoubleEnv}
      +hstep = Equal.sym(Nat, Nat.add(s, 1n+d), 1n+Nat.add(s, d), N.nat_add_succ_r(s, d))
      +hnext_j = q_eq_of_eq(
        V.qsum_j(~DoubleEnv, ~double_term, e1, s, len1, 1n+(1n+Nat.add(s, d))),
        V.qsum_j(~DoubleEnv, ~double_term, e1, s, len1, 1n+Nat.add(s, 1n+d)),
        Equal.cong(Nat, B.Q, t => V.qsum_j(~DoubleEnv, ~double_term, e1, s, len1, 1n+t),
          1n+Nat.add(s, d), Nat.add(s, 1n+d), hstep))
      +hnext_i = q_eq_of_eq(
        B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, Nat.add(s, 1n+d))),
        B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, 1n+Nat.add(s, d))),
        Equal.cong(Nat, B.Q, t => B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, t)),
          Nat.add(s, 1n+d), 1n+Nat.add(s, d), N.nat_add_succ_r(s, d)))
      +htail = B.Q.eq_trans(
        V.qsum_j(~DoubleEnv, ~double_term, e1, s, len1, 1n+(1n+Nat.add(s, d))),
        V.qsum_j(~DoubleEnv, ~double_term, e1, s, len1, 1n+Nat.add(s, 1n+d)),
        B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, 1n+Nat.add(s, d))),
        hnext_j,
        B.Q.eq_trans(
          V.qsum_j(~DoubleEnv, ~double_term, e1, s, len1, 1n+Nat.add(s, 1n+d)),
          B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, Nat.add(s, 1n+d))),
          B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, 1n+Nat.add(s, d))),
          double_col_eq_neg_row(m, r0, r1, rest, s, len1, 1n+d), hnext_i))
      B.Q.eq_trans(
        B.Q.add(double_term(e1, 1n+Nat.add(s, d), s), V.qsum_j(~DoubleEnv, ~double_term, e1, s, len1, 1n+(1n+Nat.add(s, d)))),
        B.Q.add(B.Q.neg(double_term(e2, s, Nat.add(s, d))), B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, 1n+Nat.add(s, d)))),
        B.Q.neg(B.Q.add(double_term(e2, s, Nat.add(s, d)), V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, 1n+Nat.add(s, d)))),
        B.Q.add_congr(
          double_term(e1, 1n+Nat.add(s, d), s), B.Q.neg(double_term(e2, s, Nat.add(s, d))),
          V.qsum_j(~DoubleEnv, ~double_term, e1, s, len1, 1n+(1n+Nat.add(s, d))),
          B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, 1n+Nat.add(s, d))),
          double_term_swap_pt(m, r0, r1, rest, s, d), htail),
        B.Q.eq_sym(
          B.Q.neg(B.Q.add(double_term(e2, s, Nat.add(s, d)), V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, 1n+Nat.add(s, d)))),
          B.Q.add(B.Q.neg(double_term(e2, s, Nat.add(s, d))), B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, 1n+Nat.add(s, d)))),
          B.Q.neg_add(double_term(e2, s, Nat.add(s, d)), V.qsum_i(~DoubleEnv, ~double_term, e2, s, len1, 1n+Nat.add(s, d)))))

def double_tri_lower_eq_neg_upper(+m: Nat, +r0: V.QVec(), +r1: V.QVec(), +rest: V.QMat(), +n: Nat, +s: Nat) ->
  B.Q.eq(
    tri_lower(~DoubleEnv, ~double_term, MkDoubleEnv{m, r0, r1, rest}, n, s),
    B.Q.neg(tri_upper(~DoubleEnv, ~double_term, MkDoubleEnv{m, r1, r0, rest}, n, s))):
  match n:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+n1:
      +e1 = {MkDoubleEnv{m, r0, r1, rest} : DoubleEnv}
      +e2 = {MkDoubleEnv{m, r1, r0, rest} : DoubleEnv}
      +h0 = B.Q.eq_trans(
        V.qsum_j(~DoubleEnv, ~double_term, e1, s, 1n+n1, 1n+s),
        V.qsum_j(~DoubleEnv, ~double_term, e1, s, 1n+n1, 1n+Nat.add(s, 0n)),
        B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, s)),
        q_eq_of_eq(V.qsum_j(~DoubleEnv, ~double_term, e1, s, 1n+n1, 1n+s),
          V.qsum_j(~DoubleEnv, ~double_term, e1, s, 1n+n1, 1n+Nat.add(s, 0n)),
          Equal.cong(Nat, B.Q, t => V.qsum_j(~DoubleEnv, ~double_term, e1, s, 1n+n1, 1n+t),
            s, Nat.add(s, 0n), Equal.sym(Nat, Nat.add(s, 0n), s, N.nat_add_zero_r(s)))),
        B.Q.eq_trans(
          V.qsum_j(~DoubleEnv, ~double_term, e1, s, 1n+n1, 1n+Nat.add(s, 0n)),
          B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, Nat.add(s, 0n))),
          B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, s)),
          double_col_eq_neg_row(m, r0, r1, rest, s, 1n+n1, 0n),
          q_eq_of_eq(B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, Nat.add(s, 0n))),
            B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, s)),
            Equal.cong(Nat, B.Q, t => B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, t)),
              Nat.add(s, 0n), s, N.nat_add_zero_r(s)))))
      B.Q.eq_trans(
        B.Q.add(V.qsum_j(~DoubleEnv, ~double_term, e1, s, 1n+n1, 1n+s), tri_lower(~DoubleEnv, ~double_term, e1, n1, 1n+s)),
        B.Q.add(B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, s)), B.Q.neg(tri_upper(~DoubleEnv, ~double_term, e2, n1, 1n+s))),
        B.Q.neg(B.Q.add(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, s), tri_upper(~DoubleEnv, ~double_term, e2, n1, 1n+s))),
        B.Q.add_congr(
          V.qsum_j(~DoubleEnv, ~double_term, e1, s, 1n+n1, 1n+s), B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, s)),
          tri_lower(~DoubleEnv, ~double_term, e1, n1, 1n+s), B.Q.neg(tri_upper(~DoubleEnv, ~double_term, e2, n1, 1n+s)),
          h0, double_tri_lower_eq_neg_upper(m, r0, r1, rest, n1, 1n+s)),
        B.Q.eq_sym(
          B.Q.neg(B.Q.add(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, s), tri_upper(~DoubleEnv, ~double_term, e2, n1, 1n+s))),
          B.Q.add(B.Q.neg(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, s)), B.Q.neg(tri_upper(~DoubleEnv, ~double_term, e2, n1, 1n+s))),
          B.Q.neg_add(V.qsum_i(~DoubleEnv, ~double_term, e2, s, 1n+n1, s), tri_upper(~DoubleEnv, ~double_term, e2, n1, 1n+s))))

# Adjacent row 0-1 swap negates determinant!
def mat_det_n_swap_adj_0(+m: Nat, +r0: V.QVec(), +r1: V.QVec(), +rest: V.QMat()) ->
  B.Q.eq(mat_det_n(2n+m, Con{r1, Con{r0, rest}}), B.Q.neg(mat_det_n(2n+m, Con{r0, Con{r1, rest}}))):
  +e1 = {MkDoubleEnv{m, r0, r1, rest} : DoubleEnv}
  +e2 = {MkDoubleEnv{m, r1, r0, rest} : DoubleEnv}
  +u1 = tri_upper(~DoubleEnv, ~double_term, e1, 1n+m, 0n)
  +u2 = tri_upper(~DoubleEnv, ~double_term, e2, 1n+m, 0n)
  +h12 = B.Q.eq_trans(
    mat_det_n(2n+m, Con{r0, Con{r1, rest}}),
    B.Q.add(tri_lower(~DoubleEnv, ~double_term, e1, 1n+m, 0n), u1),
    B.Q.add(B.Q.neg(u2), u1),
    B.Q.eq_trans(mat_det_n(2n+m, Con{r0, Con{r1, rest}}),
      V.qsum_ij(~DoubleEnv, ~double_term, e1, 2n+m, 0n, 1n+m, 0n),
      B.Q.add(tri_lower(~DoubleEnv, ~double_term, e1, 1n+m, 0n), u1),
      double_outer_eq(m, r0, r1, rest, 2n+m, 0n),
      rect_split_tri(~DoubleEnv, ~double_term, e1, 1n+m, 0n)),
    B.Q.add_congr(tri_lower(~DoubleEnv, ~double_term, e1, 1n+m, 0n), B.Q.neg(u2), u1, u1,
      double_tri_lower_eq_neg_upper(m, r0, r1, rest, 1n+m, 0n), B.Q.eq_refl(u1)))
  +h21 = B.Q.eq_trans(
    mat_det_n(2n+m, Con{r1, Con{r0, rest}}),
    B.Q.add(tri_lower(~DoubleEnv, ~double_term, e2, 1n+m, 0n), u2),
    B.Q.add(B.Q.neg(u1), u2),
    B.Q.eq_trans(mat_det_n(2n+m, Con{r1, Con{r0, rest}}),
      V.qsum_ij(~DoubleEnv, ~double_term, e2, 2n+m, 0n, 1n+m, 0n),
      B.Q.add(tri_lower(~DoubleEnv, ~double_term, e2, 1n+m, 0n), u2),
      double_outer_eq(m, r1, r0, rest, 2n+m, 0n),
      rect_split_tri(~DoubleEnv, ~double_term, e2, 1n+m, 0n)),
    B.Q.add_congr(tri_lower(~DoubleEnv, ~double_term, e2, 1n+m, 0n), B.Q.neg(u1), u2, u2,
      double_tri_lower_eq_neg_upper(m, r1, r0, rest, 1n+m, 0n), B.Q.eq_refl(u2)))
  +env = {Con{u1, Con{u2, Nil{}}} : R.QEnv()}
  +hneg = R.Ring.q_eq(env,
    R.QAdd{R.QNeg{R.QV{0}}, R.QV{1}},
    R.QNeg{R.QAdd{R.QNeg{R.QV{1}}, R.QV{0}}}, {==})
  B.Q.eq_trans(
    mat_det_n(2n+m, Con{r1, Con{r0, rest}}),
    B.Q.add(B.Q.neg(u1), u2),
    B.Q.neg(mat_det_n(2n+m, Con{r0, Con{r1, rest}})),
    h21,
    B.Q.eq_trans(B.Q.add(B.Q.neg(u1), u2), B.Q.neg(B.Q.add(B.Q.neg(u2), u1)), B.Q.neg(mat_det_n(2n+m, Con{r0, Con{r1, rest}})),
      hneg, B.Q.neg_congr(B.Q.add(B.Q.neg(u2), u1), mat_det_n(2n+m, Con{r0, Con{r1, rest}}),
        B.Q.eq_sym(mat_det_n(2n+m, Con{r0, Con{r1, rest}}), B.Q.add(B.Q.neg(u2), u1), h12))))

def mat_drop_col_swap_adj.go(+i: Nat, +M: V.QMat(), +j: Nat) ->
  {mat_drop_col(mat_swap_adj.go(i, M), j) == mat_swap_adj.go(i, mat_drop_col(M, j)) : V.QMat()}:
  match i M:
    case 0n Nil{}: {==}
    case 0n Con{_, Nil{}}: {==}
    case 0n Con{_, Con{_, _}}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+i1 Con{+row, rest}:
      Equal.cong(V.QMat(), V.QMat(), t => Con{qvec_drop_at(row, j), t},
        mat_drop_col(mat_swap_adj.go(i1, rest), j), mat_swap_adj.go(i1, mat_drop_col(rest, j)),
        mat_drop_col_swap_adj.go(i1, rest, j))

def mat_drop_col_swap_adj(+M: V.QMat(), +i: Nat, +j: Nat) ->
  {mat_drop_col(mat_swap_adj(M, i), j) == mat_swap_adj(mat_drop_col(M, j), i) : V.QMat()}:
  mat_drop_col_swap_adj.go(i, M, j)

def mat_swap_adj_rows.go(+i: Nat, +M: V.QMat()) -> {mat_rows(mat_swap_adj.go(i, M)) == mat_rows(M) : Nat}:
  match i M:
    case 0n Nil{}: {==}
    case 0n Con{_, Nil{}}: {==}
    case 0n Con{_, Con{_, _}}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+i1 Con{_, rest}:
      Equal.cong(Nat, Nat, t => 1n+t, mat_rows(mat_swap_adj.go(i1, rest)), mat_rows(rest), mat_swap_adj_rows.go(i1, rest))

def mat_swap_adj_rows(+M: V.QMat(), +i: Nat) -> {mat_rows(mat_swap_adj(M, i)) == mat_rows(M) : Nat}:
  mat_swap_adj_rows.go(i, M)

def mat_swap_adj_all_len.go(+c: Nat, +i: Nat, +M: V.QMat(), hall: V.AllLen(c, M)) -> V.AllLen(c, mat_swap_adj.go(i, M)):
  match i M hall:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, Nil{}} h: h
    case 0n Con{_, Con{_, _}} B.AndIntro{h0, B.AndIntro{h1, hr}}: B.AndIntro{h1, B.AndIntro{h0, hr}}
    case 1n+_ Nil{} _: Unit{}
    case 1n+i1 Con{_, rest} B.AndIntro{h0, hr}: B.AndIntro{h0, mat_swap_adj_all_len.go(c, i1, rest, hr)}

def mat_swap_adj_all_len(+c: Nat, +M: V.QMat(), +i: Nat, hall: V.AllLen(c, M)) -> V.AllLen(c, mat_swap_adj(M, i)):
  mat_swap_adj_all_len.go(c, i, M, hall)

def mat_shape_swap_adj(+r: Nat, +c: Nat, +M: V.QMat(), +i: Nat, h: Mat.mat_shape(r, c, M)) ->
  Mat.mat_shape(r, c, mat_swap_adj(M, i)):
  match h:
    case B.AndIntro{hr, hc}:
      B.AndIntro{Equal.trans(Nat, mat_rows(mat_swap_adj(M, i)), mat_rows(M), r, mat_swap_adj_rows(M, i), hr),
        mat_swap_adj_all_len(c, M, i, hc)}

def mat_det_swap_adj_hyps(mode: Nat, n: Nat, i: Nat) -> Data:
  match mode:
    case 0n: N.NatLt(2n+i, n)
    case 1n+_: N.NatLt(1n+i, n)

def mat_det_swap_adj_type(mode: Nat, +n: Nat, +rem: Nat, +j: Nat, +M: V.QMat(), +i: Nat) -> Data:
  match mode:
    case 0n: B.Q.eq(mat_det_go(n, rem, j, mat_swap_adj(M, 1n+i)), B.Q.neg(mat_det_go(n, rem, j, M)))
    case 1n+_: B.Q.eq(mat_det_n(n, mat_swap_adj(M, i)), B.Q.neg(mat_det_n(n, M)))

def mat_det_swap_adj.aux(+n: Nat, +mode: Nat, +rem: Nat, +j: Nat, +M: V.QMat(), +i: Nat,
  +hm: {mat_rows(M) == n : Nat}, +hi: mat_det_swap_adj_hyps(mode, n, i)) ->
  mat_det_swap_adj_type(mode, n, rem, j, M, i):
  match n mode rem M i hm hi:
    case 0n 0n _ _ _ _ h0: B.Empty.elim(B.Q.eq(B.Q.one(), B.Q.neg(B.Q.one())), nat_lt_zero(2n+i, h0))
    case 0n 1n+_ _ _ _ _ h0: B.Empty.elim(B.Q.eq(B.Q.one(), B.Q.neg(B.Q.one())), nat_lt_zero(1n+i, h0))
    case 1n+_ 0n 0n _ _ _ _: B.Q.eq_refl(B.Q.zero())
    case 1n+m 0n 1n+_ Nil{} _ h0 _:
      B.Empty.elim(B.Q.eq(mat_det_go(1n+m, rem, j, Nil{}), B.Q.neg(mat_det_go(1n+m, rem, j, Nil{}))), N.nat_zero_ne_succ(m, h0))
    case 1n+m 0n 1n+rem1 Con{+r0, +rest} _ h1 hi0:
      +hrest = N.nat_succ_inj(mat_rows(rest), m, h1)
      +sub = mat_drop_col(rest, j)
      +hsub_rows = Equal.trans(Nat, mat_rows(sub), mat_rows(rest), m, mat_drop_col_rows(rest, j), hrest)
      +hmin = B.Q.eq_trans(
        mat_det_n(m, mat_drop_col(mat_swap_adj(rest, i), j)),
        mat_det_n(m, mat_swap_adj(sub, i)),
        B.Q.neg(mat_det_n(m, sub)),
        q_eq_of_eq(mat_det_n(m, mat_drop_col(mat_swap_adj(rest, i), j)), mat_det_n(m, mat_swap_adj(sub, i)),
          Equal.cong(V.QMat(), B.Q, t => mat_det_n(m, t),
            mat_drop_col(mat_swap_adj(rest, i), j), mat_swap_adj(sub, i), mat_drop_col_swap_adj(rest, i, j))),
        mat_det_swap_adj.aux(m, 1n, 0n, 0n, sub, i, hsub_rows, V.nat_lt_succ_inj(1n+i, m, hi0)))
      +sj = alt_sign(j)
      +a0 = V.qvec_at(r0, j)
      +d0 = mat_det_n(m, sub)
      +hhead = B.Q.eq_trans(
        B.Q.mul(sj, B.Q.mul(a0, mat_det_n(m, mat_drop_col(mat_swap_adj(rest, i), j)))),
        B.Q.mul(sj, B.Q.mul(a0, B.Q.neg(d0))),
        B.Q.neg(B.Q.mul(sj, B.Q.mul(a0, d0))),
        B.Q.mul_congr_r(sj,
          B.Q.mul(a0, mat_det_n(m, mat_drop_col(mat_swap_adj(rest, i), j))), B.Q.mul(a0, B.Q.neg(d0)),
          B.Q.mul_congr_r(a0, mat_det_n(m, mat_drop_col(mat_swap_adj(rest, i), j)), B.Q.neg(d0), hmin)),
        B.Q.eq_trans(B.Q.mul(sj, B.Q.mul(a0, B.Q.neg(d0))), B.Q.mul(sj, B.Q.neg(B.Q.mul(a0, d0))),
          B.Q.neg(B.Q.mul(sj, B.Q.mul(a0, d0))),
          B.Q.mul_congr_r(sj, B.Q.mul(a0, B.Q.neg(d0)), B.Q.neg(B.Q.mul(a0, d0)), B.Q.mul_neg_r(a0, d0)),
          B.Q.mul_neg_r(sj, B.Q.mul(a0, d0))))
      +htail = mat_det_swap_adj.aux(1n+m, 0n, rem1, 1n+j, Con{r0, rest}, i, h1, hi0)
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(sj, B.Q.mul(a0, mat_det_n(m, mat_drop_col(mat_swap_adj(rest, i), j)))),
          mat_det_go(1n+m, rem1, 1n+j, Con{r0, mat_swap_adj(rest, i)})),
        B.Q.add(B.Q.neg(B.Q.mul(sj, B.Q.mul(a0, d0))), B.Q.neg(mat_det_go(1n+m, rem1, 1n+j, Con{r0, rest}))),
        B.Q.neg(B.Q.add(B.Q.mul(sj, B.Q.mul(a0, d0)), mat_det_go(1n+m, rem1, 1n+j, Con{r0, rest}))),
        B.Q.add_congr(
          B.Q.mul(sj, B.Q.mul(a0, mat_det_n(m, mat_drop_col(mat_swap_adj(rest, i), j)))),
          B.Q.neg(B.Q.mul(sj, B.Q.mul(a0, d0))),
          mat_det_go(1n+m, rem1, 1n+j, Con{r0, mat_swap_adj(rest, i)}),
          B.Q.neg(mat_det_go(1n+m, rem1, 1n+j, Con{r0, rest})), hhead, htail),
        B.Q.eq_sym(
          B.Q.neg(B.Q.add(B.Q.mul(sj, B.Q.mul(a0, d0)), mat_det_go(1n+m, rem1, 1n+j, Con{r0, rest}))),
          B.Q.add(B.Q.neg(B.Q.mul(sj, B.Q.mul(a0, d0))), B.Q.neg(mat_det_go(1n+m, rem1, 1n+j, Con{r0, rest}))),
          B.Q.neg_add(B.Q.mul(sj, B.Q.mul(a0, d0)), mat_det_go(1n+m, rem1, 1n+j, Con{r0, rest}))))
    case 1n+m 1n+0n _ Nil{} 0n h0 _:
      B.Empty.elim(B.Q.eq(mat_det_n(1n+m, Nil{}), B.Q.neg(mat_det_n(1n+m, Nil{}))), N.nat_zero_ne_succ(m, h0))
    case 1n+m 1n+0n _ Con{_, Nil{}} 0n h1 hi0:
      +hm0 = N.nat_succ_inj(0n, m, h1)
      B.Empty.elim(B.Q.eq(mat_det_n(1n+m, M), B.Q.neg(mat_det_n(1n+m, M))),
        nat_lt_zero(0n, N.nat_lt_rew_r(0n, m, 0n, Equal.sym(Nat, 0n, m, hm0), V.nat_lt_succ_inj(0n, m, hi0))))
    case 1n+0n 1n+0n _ Con{_, Con{_, rest}} 0n h1 _:
      B.Empty.elim(B.Q.eq(mat_det_n(1n, mat_swap_adj(M, 0n)), B.Q.neg(mat_det_n(1n, M))),
        N.nat_succ_ne_zero(mat_rows(rest), N.nat_succ_inj(1n+mat_rows(rest), 0n, h1)))
    case 2n+m2 1n+0n _ Con{+r0, Con{+r1, +rest}} 0n _ _:
      mat_det_n_swap_adj_0(m2, r0, r1, rest)
    case 1n+0n 1n+0n _ _ 1n+i1 h1 hi1:
      mat_det_swap_adj.aux(1n, 0n, 1n, 0n, M, i1, h1, hi1)
    case 2n+m2 1n+0n _ _ 1n+i1 h1 hi1:
      mat_det_swap_adj.aux(2n+m2, 0n, 2n+m2, 0n, M, i1, h1, hi1)
    case 1n+m 2n+m2 _ _ _ h1 hi1:
      mat_det_swap_adj.aux(1n+m, 1n+m2, rem, j, M, i, h1, hi1)

def mat_det_n_swap_adj(+n: Nat, +M: V.QMat(), +i: Nat,
  +hm: {mat_rows(M) == n : Nat}, +hi: N.NatLt(1n+i, n)) ->
  B.Q.eq(mat_det_n(n, mat_swap_adj(M, i)), B.Q.neg(mat_det_n(n, M))):
  mat_det_swap_adj.aux(n, 1n, 0n, 0n, M, i, hm, hi)

# Entrywise formulas for `mat_swap_adj` and `mat_swap_rows`:
def mat_row_swap_adj_i.go(+r: Nat, +i: Nat, +M: V.QMat(), hm: {mat_rows(M) == r : Nat}, hi: N.NatLt(1n+i, r)) ->
  {mat_row(mat_swap_adj.go(i, M), i) == mat_row(M, 1n+i) : V.QVec()}:
  match r i M hm hi:
    case 0n _ _ _ h0: B.Empty.elim({mat_row(mat_swap_adj.go(i, M), i) == mat_row(M, 1n+i) : V.QVec()}, nat_lt_zero(1n+i, h0))
    case 1n+r1 0n Nil{} h0 _: B.Empty.elim({Nil{} == Nil{} : V.QVec()}, N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 0n Con{_, Nil{}} h1 hi0:
      B.Empty.elim({mat_row(M, 0n) == Nil{} : V.QVec()},
        nat_lt_zero(0n, N.nat_lt_rew_r(0n, r1, 0n, Equal.sym(Nat, 0n, r1, N.nat_succ_inj(0n, r1, h1)), V.nat_lt_succ_inj(0n, r1, hi0))))
    case 1n+_ 0n Con{_, Con{_, _}} _ _: {==}
    case 1n+r1 1n+i1 Nil{} h0 _: B.Empty.elim({Nil{} == Nil{} : V.QVec()}, N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 1n+i1 Con{_, rest} h1 hi1:
      mat_row_swap_adj_i.go(r1, i1, rest, N.nat_succ_inj(mat_rows(rest), r1, h1), V.nat_lt_succ_inj(1n+i1, r1, hi1))

def mat_row_swap_adj_i(+r: Nat, +M: V.QMat(), +i: Nat, hm: {mat_rows(M) == r : Nat}, hi: N.NatLt(1n+i, r)) ->
  {mat_row(mat_swap_adj(M, i), i) == mat_row(M, 1n+i) : V.QVec()}:
  mat_row_swap_adj_i.go(r, i, M, hm, hi)

def mat_row_swap_adj_succ.go(+r: Nat, +i: Nat, +M: V.QMat(), hm: {mat_rows(M) == r : Nat}, hi: N.NatLt(1n+i, r)) ->
  {mat_row(mat_swap_adj.go(i, M), 1n+i) == mat_row(M, i) : V.QVec()}:
  match r i M hm hi:
    case 0n _ _ _ h0: B.Empty.elim({mat_row(mat_swap_adj.go(i, M), 1n+i) == mat_row(M, i) : V.QVec()}, nat_lt_zero(1n+i, h0))
    case 1n+r1 0n Nil{} h0 _: B.Empty.elim({Nil{} == Nil{} : V.QVec()}, N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 0n Con{_, Nil{}} h1 hi0:
      B.Empty.elim({Nil{} == mat_row(M, 0n) : V.QVec()},
        nat_lt_zero(0n, N.nat_lt_rew_r(0n, r1, 0n, Equal.sym(Nat, 0n, r1, N.nat_succ_inj(0n, r1, h1)), V.nat_lt_succ_inj(0n, r1, hi0))))
    case 1n+_ 0n Con{_, Con{_, _}} _ _: {==}
    case 1n+r1 1n+i1 Nil{} h0 _: B.Empty.elim({Nil{} == Nil{} : V.QVec()}, N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 1n+i1 Con{_, rest} h1 hi1:
      mat_row_swap_adj_succ.go(r1, i1, rest, N.nat_succ_inj(mat_rows(rest), r1, h1), V.nat_lt_succ_inj(1n+i1, r1, hi1))

def mat_row_swap_adj_succ(+r: Nat, +M: V.QMat(), +i: Nat, hm: {mat_rows(M) == r : Nat}, hi: N.NatLt(1n+i, r)) ->
  {mat_row(mat_swap_adj(M, i), 1n+i) == mat_row(M, i) : V.QVec()}:
  mat_row_swap_adj_succ.go(r, i, M, hm, hi)

def mat_row_swap_adj_other.go(+i: Nat, +M: V.QMat(), +k: Nat,
  h1: B.Not({k == i : Nat}), h2: B.Not({k == 1n+i : Nat})) ->
  {mat_row(mat_swap_adj.go(i, M), k) == mat_row(M, k) : V.QVec()}:
  match i M k:
    case 0n Nil{} _: {==}
    case 1n+_ Nil{} _: {==}
    case 0n Con{_, Nil{}} _: {==}
    case 0n Con{_, Con{_, _}} 0n: B.Empty.elim({mat_row(mat_swap_adj.go(0n, M), 0n) == mat_row(M, 0n) : V.QVec()}, h1({==}))
    case 0n Con{_, Con{_, _}} 1n+0n: B.Empty.elim({mat_row(mat_swap_adj.go(0n, M), 1n) == mat_row(M, 1n) : V.QVec()}, h2({==}))
    case 0n Con{_, Con{_, _}} 2n+_: {==}
    case 1n+_ Con{_, _} 0n: {==}
    case 1n+i1 Con{_, rest} 1n+k1:
      mat_row_swap_adj_other.go(i1, rest, k1,
        he => h1(Equal.cong(Nat, Nat, t => 1n+t, k1, i1, he)),
        he => h2(Equal.cong(Nat, Nat, t => 1n+t, k1, 1n+i1, he)))

def mat_row_swap_adj_other(+M: V.QMat(), +i: Nat, +k: Nat,
  h1: B.Not({k == i : Nat}), h2: B.Not({k == 1n+i : Nat})) ->
  {mat_row(mat_swap_adj(M, i), k) == mat_row(M, k) : V.QVec()}:
  mat_row_swap_adj_other.go(i, M, k, h1, h2)

def mat_shape_swap_rows(+r: Nat, +c: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  +h: Mat.mat_shape(r, c, M), +hi: N.NatLt(i, r), +hj: N.NatLt(j, r)) ->
  Mat.mat_shape(r, c, mat_swap_rows(M, i, j)):
  mat_shape_set_row(r, c, mat_set_row(M, i, mat_row(M, j)), j, mat_row(M, i),
    mat_shape_set_row(r, c, M, i, mat_row(M, j), h, mat_row_len(r, c, M, h, j, hj)),
    mat_row_len(r, c, M, h, i, hi))

def mat_row_swap_rows_i(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  +hm: {mat_rows(M) == r : Nat}, +hi: N.NatLt(i, r), hne: B.Not({i == j : Nat})) ->
  {mat_row(mat_swap_rows(M, i, j), i) == mat_row(M, j) : V.QVec()}:
  Equal.trans(V.QVec(),
    mat_row(mat_set_row(mat_set_row(M, i, mat_row(M, j)), j, mat_row(M, i)), i),
    mat_row(mat_set_row(M, i, mat_row(M, j)), i),
    mat_row(M, j),
    mat_row_set_row_ne(mat_set_row(M, i, mat_row(M, j)), j, i, mat_row(M, i), he => hne(Equal.sym(Nat, j, i, he))),
    mat_row_set_row_eq(r, M, i, mat_row(M, j), hm, hi))

def mat_row_swap_rows_j(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  +hm: {mat_rows(M) == r : Nat}, +hj: N.NatLt(j, r)) ->
  {mat_row(mat_swap_rows(M, i, j), j) == mat_row(M, i) : V.QVec()}:
  mat_row_set_row_eq(r, mat_set_row(M, i, mat_row(M, j)), j, mat_row(M, i),
    Equal.trans(Nat, mat_rows(mat_set_row(M, i, mat_row(M, j))), mat_rows(M), r,
      mat_set_row_rows(M, i, mat_row(M, j)), hm), hj)

def mat_row_swap_rows_other(+M: V.QMat(), +i: Nat, +j: Nat, +k: Nat,
  h1: B.Not({k == i : Nat}), h2: B.Not({k == j : Nat})) ->
  {mat_row(mat_swap_rows(M, i, j), k) == mat_row(M, k) : V.QVec()}:
  Equal.trans(V.QVec(),
    mat_row(mat_set_row(mat_set_row(M, i, mat_row(M, j)), j, mat_row(M, i)), k),
    mat_row(mat_set_row(M, i, mat_row(M, j)), k),
    mat_row(M, k),
    mat_row_set_row_ne(mat_set_row(M, i, mat_row(M, j)), j, k, mat_row(M, i), he => h2(Equal.sym(Nat, j, k, he))),
    mat_row_set_row_ne(M, i, k, mat_row(M, j), he => h1(Equal.sym(Nat, i, k, he))))

def nat_succ_ne_self(+a: Nat, h: {1n+a == a : Nat}) -> Empty:
  N.nat_lt_irrefl(a, B.ExIntro{0n, Equal.trans(Nat, 1n+Nat.add(a, 0n), 1n+a, a,
    Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, 0n), a, N.nat_add_zero_r(a)), h)})

def mat_row_eq_imp_mat_eq.go(+r: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: {mat_rows(A) == r : Nat}, +hb: {mat_rows(B) == r : Nat},
  +k: Nat, +rem: Nat) -> Unit: Unit{}

# Helper: two matrices of same shape with equal rows at every k < r are Mat.mat_eq!
def mat_eq_of_rows_eq(~E: Data, ~r_of: @+e: E -> Nat, ~c_of: @+e: E -> Nat,
  ~A_of: @+e: E -> V.QMat(), ~B_of: @+e: E -> V.QMat(),
  ~hrow: @+e: E -> @+k: Nat -> N.NatLt(k, r_of(e)) -> V.qvec_eq(mat_row(A_of(e), k), mat_row(B_of(e), k)),
  +e: E, ha: Mat.mat_shape(r_of(e), c_of(e), A_of(e)), hb: Mat.mat_shape(r_of(e), c_of(e), B_of(e))) ->
  Mat.mat_eq(A_of(e), B_of(e)):
  mat_eq_of_at_lt(~E, ~r_of, ~c_of, ~A_of, ~B_of,
    ~(+e0 => +i => +j => hi => _ =>
      B.Q.eq_trans(Mat.mat_at(A_of(e0), i, j), V.qvec_at(mat_row(A_of(e0), i), j), Mat.mat_at(B_of(e0), i, j),
        q_eq_of_eq(Mat.mat_at(A_of(e0), i, j), V.qvec_at(mat_row(A_of(e0), i), j), mat_at_eq_row_at(A_of(e0), i, j)),
        B.Q.eq_trans(V.qvec_at(mat_row(A_of(e0), i), j), V.qvec_at(mat_row(B_of(e0), i), j), Mat.mat_at(B_of(e0), i, j),
          Mat.qvec_at_eq_of_eq(mat_row(A_of(e0), i), mat_row(B_of(e0), i), hrow(e0, i, hi), j),
          q_eq_of_eq(V.qvec_at(mat_row(B_of(e0), i), j), Mat.mat_at(B_of(e0), i, j),
            Equal.sym(B.Q, Mat.mat_at(B_of(e0), i, j), V.qvec_at(mat_row(B_of(e0), i), j), mat_at_eq_row_at(B_of(e0), i, j)))))),
    e, ha, hb)

# Swap-rows identities: (1) swap(i, 1+i) == swap_adj(i), (2) swap(i, j) == swap(j, i),
# (3) swap(i, j) == swap_adj(i) o swap(1+i, j) o swap_adj(i) for 1+i < j.
type SwapAdjEqEnv is Data:
  MkSwapAdjEqEnv{r: Nat, c: Nat, M: V.QMat(), i: Nat, hm: Mat.mat_shape(r, c, M), hi: N.NatLt(1n+i, r)}

def SwapAdjEqEnv.r(+e: SwapAdjEqEnv) -> Nat:
  match e:
    case MkSwapAdjEqEnv{r, _, _, _, _, _}: r

def SwapAdjEqEnv.c(+e: SwapAdjEqEnv) -> Nat:
  match e:
    case MkSwapAdjEqEnv{_, c, _, _, _, _}: c

def SwapAdjEqEnv.lhs(+e: SwapAdjEqEnv) -> V.QMat():
  match e:
    case MkSwapAdjEqEnv{_, _, M, i, _, _}: mat_swap_rows(M, i, 1n+i)

def SwapAdjEqEnv.rhs(+e: SwapAdjEqEnv) -> V.QMat():
  match e:
    case MkSwapAdjEqEnv{_, _, M, i, _, _}: mat_swap_adj(M, i)

def NatNe(a: Nat, b: Nat) -> Data:
  B.POr<&2, &2, N.NatLt(a, b), N.NatLt(b, a)>

def nat_lt_rew_l(+a1: Nat, +a2: Nat, +b: Nat, h: {a1 == a2 : Nat}, hlt: N.NatLt(a1, b)) -> N.NatLt(a2, b):
  match hlt:
    case B.ExIntro{+d, hd}:
      B.ExIntro{d, Equal.trans(Nat, 1n+Nat.add(a2, d), 1n+Nat.add(a1, d), b,
        Equal.cong(Nat, Nat, t => 1n+Nat.add(t, d), a2, a1, Equal.sym(Nat, a1, a2, h)), hd)}

def nat_lt_ne(+a: Nat, +b: Nat, hlt: N.NatLt(a, b), heq: {a == b : Nat}) -> Empty:
  N.nat_lt_irrefl(b, nat_lt_rew_l(a, b, b, heq, hlt))

def nat_ne_to_not(+a: Nat, +b: Nat, h: NatNe(a, b), he: {a == b : Nat}) -> Empty:
  match h:
    case B.OrL{hlt}: nat_lt_ne(a, b, hlt, he)
    case B.OrR{hgt}: nat_lt_ne(b, a, hgt, Equal.sym(Nat, a, b, he))

def nat_ne_sym(+a: Nat, +b: Nat, h: NatNe(a, b)) -> NatNe(b, a):
  match h:
    case B.OrL{h1}: B.OrR{h1}
    case B.OrR{h2}: B.OrL{h2}

def nat_ne_of_not.go(+a: Nat, +b: Nat, hne: B.Not({a == b : Nat}),
  tri: B.POr<&2, &2, {a == b : Nat}, NatNe(a, b)>) -> NatNe(a, b):
  match tri:
    case B.OrL{he}: B.Empty.elim(NatNe(a, b), hne(he))
    case B.OrR{h}: h

def nat_ne_of_not(+a: Nat, +b: Nat, hne: B.Not({a == b : Nat})) -> NatNe(a, b):
  nat_ne_of_not.go(a, b, hne, N.nat_trichotomy(a, b))

def swap_rows_eq_adj.step2(+r: Nat, +M: V.QMat(), +i: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hi1: N.NatLt(1n+i, r),
  +hki: NatNe(k, i),
  d2: B.POr<&2, &2, {k == 1n+i : Nat}, NatNe(k, 1n+i)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, 1n+i), k), mat_row(mat_swap_adj(M, i), k)):
  match d2:
    case B.OrL{+hek}:
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, 1n+i), k), mat_row(mat_swap_adj(M, i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, 1n+i), k), mat_row(M, i), mat_row(mat_swap_adj(M, i), k),
          Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, 1n+i), k), mat_row(mat_swap_rows(M, i, 1n+i), 1n+i), mat_row(M, i),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, 1n+i), t), k, 1n+i, hek),
            mat_row_swap_rows_j(r, M, i, 1n+i, hr, hi1)),
          Equal.trans(V.QVec(), mat_row(M, i), mat_row(mat_swap_adj(M, i), 1n+i), mat_row(mat_swap_adj(M, i), k),
            Equal.sym(V.QVec(), mat_row(mat_swap_adj(M, i), 1n+i), mat_row(M, i), mat_row_swap_adj_succ(r, M, i, hr, hi1)),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_adj(M, i), t), 1n+i, k, Equal.sym(Nat, k, 1n+i, hek)))))
    case B.OrR{+hnek}:
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, 1n+i), k), mat_row(mat_swap_adj(M, i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, 1n+i), k), mat_row(M, k), mat_row(mat_swap_adj(M, i), k),
          mat_row_swap_rows_other(M, i, 1n+i, k, he => nat_ne_to_not(k, i, hki, he), he => nat_ne_to_not(k, 1n+i, hnek, he)),
          Equal.sym(V.QVec(), mat_row(mat_swap_adj(M, i), k), mat_row(M, k),
            mat_row_swap_adj_other(M, i, k, he => nat_ne_to_not(k, i, hki, he), he => nat_ne_to_not(k, 1n+i, hnek, he)))))

def swap_rows_eq_adj.step1(+r: Nat, +M: V.QMat(), +i: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hi1: N.NatLt(1n+i, r),
  d1: B.POr<&2, &2, {k == i : Nat}, NatNe(k, i)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, 1n+i), k), mat_row(mat_swap_adj(M, i), k)):
  match d1:
    case B.OrL{+hek}:
      +hi = V.nat_lt_of_succ_lt(i, r, hi1)
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, 1n+i), k), mat_row(mat_swap_adj(M, i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, 1n+i), k), mat_row(M, 1n+i), mat_row(mat_swap_adj(M, i), k),
          Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, 1n+i), k), mat_row(mat_swap_rows(M, i, 1n+i), i), mat_row(M, 1n+i),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, 1n+i), t), k, i, hek),
            mat_row_swap_rows_i(r, M, i, 1n+i, hr, hi, he => nat_succ_ne_self(i, Equal.sym(Nat, i, 1n+i, he)))),
          Equal.trans(V.QVec(), mat_row(M, 1n+i), mat_row(mat_swap_adj(M, i), i), mat_row(mat_swap_adj(M, i), k),
            Equal.sym(V.QVec(), mat_row(mat_swap_adj(M, i), i), mat_row(M, 1n+i), mat_row_swap_adj_i(r, M, i, hr, hi1)),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_adj(M, i), t), i, k, Equal.sym(Nat, k, i, hek)))))
    case B.OrR{+hki}: swap_rows_eq_adj.step2(r, M, i, k, hr, hi1, hki, N.nat_trichotomy(k, 1n+i))

def swap_rows_eq_adj.row(+e: SwapAdjEqEnv, +k: Nat, _: N.NatLt(k, SwapAdjEqEnv.r(e))) ->
  V.qvec_eq(mat_row(SwapAdjEqEnv.lhs(e), k), mat_row(SwapAdjEqEnv.rhs(e), k)):
  match e:
    case MkSwapAdjEqEnv{r, c, M, i, hm, hi1}:
      swap_rows_eq_adj.step1(r, M, i, k, mat_shape_rows(r, c, M, hm), hi1, N.nat_trichotomy(k, i))

def mat_swap_rows_eq_adj(+r: Nat, +c: Nat, +M: V.QMat(), +i: Nat,
  +hm: Mat.mat_shape(r, c, M), +hi1: N.NatLt(1n+i, r)) ->
  Mat.mat_eq(mat_swap_rows(M, i, 1n+i), mat_swap_adj(M, i)):
  mat_eq_of_rows_eq(~SwapAdjEqEnv, ~SwapAdjEqEnv.r, ~SwapAdjEqEnv.c, ~SwapAdjEqEnv.lhs, ~SwapAdjEqEnv.rhs,
    ~swap_rows_eq_adj.row, MkSwapAdjEqEnv{r, c, M, i, hm, hi1},
    mat_shape_swap_rows(r, c, M, i, 1n+i, hm, V.nat_lt_of_succ_lt(i, r, hi1), hi1),
    mat_shape_swap_adj(r, c, M, i, hm))

# Symmetry of mat_swap_rows: `swap(i, j) == swap(j, i)`.
type SwapSymEnv is Data:
  MkSwapSymEnv{r: Nat, c: Nat, M: V.QMat(), i: Nat, j: Nat, hm: Mat.mat_shape(r, c, M), hi: N.NatLt(i, r), hj: N.NatLt(j, r)}

def SwapSymEnv.r(+e: SwapSymEnv) -> Nat:
  match e:
    case MkSwapSymEnv{r, _, _, _, _, _, _, _}: r

def SwapSymEnv.c(+e: SwapSymEnv) -> Nat:
  match e:
    case MkSwapSymEnv{_, c, _, _, _, _, _, _}: c

def SwapSymEnv.lhs(+e: SwapSymEnv) -> V.QMat():
  match e:
    case MkSwapSymEnv{_, _, M, i, j, _, _, _}: mat_swap_rows(M, i, j)

def SwapSymEnv.rhs(+e: SwapSymEnv) -> V.QMat():
  match e:
    case MkSwapSymEnv{_, _, M, i, j, _, _, _}: mat_swap_rows(M, j, i)

def swap_sym.step3(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hi: N.NatLt(i, r), +hj: N.NatLt(j, r),
  +hij: NatNe(i, j), +hki: NatNe(k, i),
  d2: B.POr<&2, &2, {k == j : Nat}, NatNe(k, j)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, j, i), k)):
  match d2:
    case B.OrL{+hkj}:
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, j, i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, i), mat_row(mat_swap_rows(M, j, i), k),
          Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, i, j), j), mat_row(M, i),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, j), t), k, j, hkj),
            mat_row_swap_rows_j(r, M, i, j, hr, hj)),
          Equal.trans(V.QVec(), mat_row(M, i), mat_row(mat_swap_rows(M, j, i), j), mat_row(mat_swap_rows(M, j, i), k),
            Equal.sym(V.QVec(), mat_row(mat_swap_rows(M, j, i), j), mat_row(M, i),
              mat_row_swap_rows_i(r, M, j, i, hr, hj, he => nat_ne_to_not(i, j, hij, Equal.sym(Nat, j, i, he)))),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, j, i), t), j, k, Equal.sym(Nat, k, j, hkj)))))
    case B.OrR{+hnkj}:
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, j, i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, k), mat_row(mat_swap_rows(M, j, i), k),
          mat_row_swap_rows_other(M, i, j, k, he => nat_ne_to_not(k, i, hki, he), he => nat_ne_to_not(k, j, hnkj, he)),
          Equal.sym(V.QVec(), mat_row(mat_swap_rows(M, j, i), k), mat_row(M, k),
            mat_row_swap_rows_other(M, j, i, k, he => nat_ne_to_not(k, j, hnkj, he), he => nat_ne_to_not(k, i, hki, he)))))

def swap_sym.step2(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hi: N.NatLt(i, r), +hj: N.NatLt(j, r),
  +hij: NatNe(i, j),
  d1: B.POr<&2, &2, {k == i : Nat}, NatNe(k, i)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, j, i), k)):
  match d1:
    case B.OrL{+hki}:
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, j, i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, j), mat_row(mat_swap_rows(M, j, i), k),
          Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, i, j), i), mat_row(M, j),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, j), t), k, i, hki),
            mat_row_swap_rows_i(r, M, i, j, hr, hi, he => nat_ne_to_not(i, j, hij, he))),
          Equal.trans(V.QVec(), mat_row(M, j), mat_row(mat_swap_rows(M, j, i), i), mat_row(mat_swap_rows(M, j, i), k),
            Equal.sym(V.QVec(), mat_row(mat_swap_rows(M, j, i), i), mat_row(M, j), mat_row_swap_rows_j(r, M, j, i, hr, hi)),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, j, i), t), i, k, Equal.sym(Nat, k, i, hki)))))
    case B.OrR{+hnki}: swap_sym.step3(r, M, i, j, k, hr, hi, hj, hij, hnki, N.nat_trichotomy(k, j))

def swap_sym.step1(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hi: N.NatLt(i, r), +hj: N.NatLt(j, r),
  dij: B.POr<&2, &2, {i == j : Nat}, NatNe(i, j)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, j, i), k)):
  match dij:
    case B.OrL{+he}:
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, j, i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, i, i), k), mat_row(mat_swap_rows(M, j, i), k),
          Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, t), k), j, i, Equal.sym(Nat, i, j, he)),
          Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, t, i), k), i, j, he)))
    case B.OrR{+hij}: swap_sym.step2(r, M, i, j, k, hr, hi, hj, hij, N.nat_trichotomy(k, i))

def swap_sym.row(+e: SwapSymEnv, +k: Nat, _: N.NatLt(k, SwapSymEnv.r(e))) ->
  V.qvec_eq(mat_row(SwapSymEnv.lhs(e), k), mat_row(SwapSymEnv.rhs(e), k)):
  match e:
    case MkSwapSymEnv{r, c, M, i, j, hm, hi, hj}:
      swap_sym.step1(r, M, i, j, k, mat_shape_rows(r, c, M, hm), hi, hj, N.nat_trichotomy(i, j))

def mat_swap_rows_sym(+r: Nat, +c: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  +hm: Mat.mat_shape(r, c, M), +hi: N.NatLt(i, r), +hj: N.NatLt(j, r)) ->
  Mat.mat_eq(mat_swap_rows(M, i, j), mat_swap_rows(M, j, i)):
  mat_eq_of_rows_eq(~SwapSymEnv, ~SwapSymEnv.r, ~SwapSymEnv.c, ~SwapSymEnv.lhs, ~SwapSymEnv.rhs,
    ~swap_sym.row, MkSwapSymEnv{r, c, M, i, j, hm, hi, hj},
    mat_shape_swap_rows(r, c, M, i, j, hm, hi, hj),
    mat_shape_swap_rows(r, c, M, j, i, hm, hj, hi))

# 3-swap decomposition: for `1+i < j`, `swap(i, j) == swap_adj(i) o swap(1+i, j) o swap_adj(i)`.
type SwapDecompEnv is Data:
  MkSwapDecompEnv{r: Nat, c: Nat, M: V.QMat(), i: Nat, j: Nat, hm: Mat.mat_shape(r, c, M),
    hij: N.NatLt(1n+i, j), hj: N.NatLt(j, r)}

def SwapDecompEnv.r(+e: SwapDecompEnv) -> Nat:
  match e:
    case MkSwapDecompEnv{r, _, _, _, _, _, _, _}: r

def SwapDecompEnv.c(+e: SwapDecompEnv) -> Nat:
  match e:
    case MkSwapDecompEnv{_, c, _, _, _, _, _, _}: c

def SwapDecompEnv.lhs(+e: SwapDecompEnv) -> V.QMat():
  match e:
    case MkSwapDecompEnv{_, _, M, i, j, _, _, _}: mat_swap_rows(M, i, j)

def SwapDecompEnv.rhs(+e: SwapDecompEnv) -> V.QMat():
  match e:
    case MkSwapDecompEnv{_, _, M, i, j, _, _, _}: mat_swap_adj(mat_swap_rows(mat_swap_adj(M, i), 1n+i, j), i)

def nat_lt_trans(+a: Nat, +b: Nat, +c: Nat, h1: N.NatLt(a, b), h2: N.NatLt(b, c)) -> N.NatLt(a, c):
  match h1 h2:
    case B.ExIntro{+d1, hd1} B.ExIntro{+d2, hd2}:
      B.ExIntro{Nat.add(d1, 1n+d2),
        Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, 1n+d2)), 1n+Nat.add(1n+Nat.add(a, d1), d2), c,
          Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, 1n+d2)), 1n+Nat.add(Nat.add(a, d1), 1n+d2), 1n+Nat.add(1n+Nat.add(a, d1), d2),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, Nat.add(d1, 1n+d2)), Nat.add(Nat.add(a, d1), 1n+d2),
              Equal.sym(Nat, Nat.add(Nat.add(a, d1), 1n+d2), Nat.add(a, Nat.add(d1, 1n+d2)), N.nat_add_assoc(a, d1, 1n+d2))),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(Nat.add(a, d1), 1n+d2), 1n+Nat.add(Nat.add(a, d1), d2),
              N.nat_add_succ_r(Nat.add(a, d1), d2))),
          Equal.trans(Nat, 1n+Nat.add(1n+Nat.add(a, d1), d2), 1n+Nat.add(b, d2), c,
            Equal.cong(Nat, Nat, t => 1n+Nat.add(t, d2), 1n+Nat.add(a, d1), b, hd1), hd2))}

def swap_decomp.step3(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hij: N.NatLt(1n+i, j), +hj: N.NatLt(j, r),
  +hki: NatNe(k, i), +hk1: NatNe(k, 1n+i),
  d3: B.POr<&2, &2, {k == j : Nat}, NatNe(k, j)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_adj(mat_swap_rows(mat_swap_adj(M, i), 1n+i, j), i), k)):
  match d3:
    case B.OrL{+hkj}:
      +M1 = mat_swap_adj(M, i)
      +hr1 = Equal.trans(Nat, mat_rows(M1), mat_rows(M), r, mat_swap_adj_rows(M, i), hr)
      +hi1 = nat_lt_trans(1n+i, j, r, hij, hj)
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_adj(mat_swap_rows(M1, 1n+i, j), i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, i),
          mat_row(mat_swap_adj(mat_swap_rows(M1, 1n+i, j), i), k),
          Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, i, j), j), mat_row(M, i),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, j), t), k, j, hkj),
            mat_row_swap_rows_j(r, M, i, j, hr, hj)),
          Equal.sym(V.QVec(), mat_row(mat_swap_adj(mat_swap_rows(M1, 1n+i, j), i), k), mat_row(M, i),
            Equal.trans(V.QVec(), mat_row(mat_swap_adj(mat_swap_rows(M1, 1n+i, j), i), k),
              mat_row(mat_swap_rows(M1, 1n+i, j), k), mat_row(M, i),
              mat_row_swap_adj_other(mat_swap_rows(M1, 1n+i, j), i, k, he => nat_ne_to_not(k, i, hki, he), he => nat_ne_to_not(k, 1n+i, hk1, he)),
              Equal.trans(V.QVec(), mat_row(mat_swap_rows(M1, 1n+i, j), k), mat_row(M1, 1n+i), mat_row(M, i),
                Equal.trans(V.QVec(), mat_row(mat_swap_rows(M1, 1n+i, j), k), mat_row(mat_swap_rows(M1, 1n+i, j), j), mat_row(M1, 1n+i),
                  Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M1, 1n+i, j), t), k, j, hkj),
                  mat_row_swap_rows_j(r, M1, 1n+i, j, hr1, hj)),
                mat_row_swap_adj_succ(r, M, i, hr, hi1))))))
    case B.OrR{+hnkj}:
      +M1 = mat_swap_adj(M, i)
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_adj(mat_swap_rows(M1, 1n+i, j), i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, k),
          mat_row(mat_swap_adj(mat_swap_rows(M1, 1n+i, j), i), k),
          mat_row_swap_rows_other(M, i, j, k, he => nat_ne_to_not(k, i, hki, he), he => nat_ne_to_not(k, j, hnkj, he)),
          Equal.sym(V.QVec(), mat_row(mat_swap_adj(mat_swap_rows(M1, 1n+i, j), i), k), mat_row(M, k),
            Equal.trans(V.QVec(), mat_row(mat_swap_adj(mat_swap_rows(M1, 1n+i, j), i), k),
              mat_row(mat_swap_rows(M1, 1n+i, j), k), mat_row(M, k),
              mat_row_swap_adj_other(mat_swap_rows(M1, 1n+i, j), i, k, he => nat_ne_to_not(k, i, hki, he), he => nat_ne_to_not(k, 1n+i, hk1, he)),
              Equal.trans(V.QVec(), mat_row(mat_swap_rows(M1, 1n+i, j), k), mat_row(M1, k), mat_row(M, k),
                mat_row_swap_rows_other(M1, 1n+i, j, k, he => nat_ne_to_not(k, 1n+i, hk1, he), he => nat_ne_to_not(k, j, hnkj, he)),
                mat_row_swap_adj_other(M, i, k, he => nat_ne_to_not(k, i, hki, he), he => nat_ne_to_not(k, 1n+i, hk1, he)))))))

def swap_decomp.step2(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hij: N.NatLt(1n+i, j), +hj: N.NatLt(j, r),
  +hki: NatNe(k, i),
  d2: B.POr<&2, &2, {k == 1n+i : Nat}, NatNe(k, 1n+i)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_adj(mat_swap_rows(mat_swap_adj(M, i), 1n+i, j), i), k)):
  match d2:
    case B.OrL{+hk1}:
      +M1 = mat_swap_adj(M, i)
      +M2 = mat_swap_rows(M1, 1n+i, j)
      +hr1 = Equal.trans(Nat, mat_rows(M1), mat_rows(M), r, mat_swap_adj_rows(M, i), hr)
      +hr2 = Equal.trans(Nat, mat_rows(M2), mat_rows(M1), r,
        Equal.trans(Nat, mat_rows(M2), mat_rows(mat_set_row(M1, 1n+i, mat_row(M1, j))), mat_rows(M1),
          mat_set_row_rows(mat_set_row(M1, 1n+i, mat_row(M1, j)), j, mat_row(M1, 1n+i)),
          mat_set_row_rows(M1, 1n+i, mat_row(M1, j))), hr1)
      +hi1 = nat_lt_trans(1n+i, j, r, hij, hj)
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_adj(M2, i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, 1n+i), mat_row(mat_swap_adj(M2, i), k),
          Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, k), mat_row(M, 1n+i),
            mat_row_swap_rows_other(M, i, j, k, he => nat_ne_to_not(k, i, hki, he),
              hkj => nat_lt_ne(1n+i, j, hij, Equal.trans(Nat, 1n+i, k, j, Equal.sym(Nat, k, 1n+i, hk1), hkj))),
            Equal.cong(Nat, V.QVec(), t => mat_row(M, t), k, 1n+i, hk1)),
          Equal.sym(V.QVec(), mat_row(mat_swap_adj(M2, i), k), mat_row(M, 1n+i),
            Equal.trans(V.QVec(), mat_row(mat_swap_adj(M2, i), k), mat_row(mat_swap_adj(M2, i), 1n+i), mat_row(M, 1n+i),
              Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_adj(M2, i), t), k, 1n+i, hk1),
              Equal.trans(V.QVec(), mat_row(mat_swap_adj(M2, i), 1n+i), mat_row(M2, i), mat_row(M, 1n+i),
                mat_row_swap_adj_succ(r, M2, i, hr2, hi1),
                Equal.trans(V.QVec(), mat_row(M2, i), mat_row(M1, i), mat_row(M, 1n+i),
                  mat_row_swap_rows_other(M1, 1n+i, j, i,
                    he => nat_succ_ne_self(i, Equal.sym(Nat, i, 1n+i, he)),
                    he => nat_lt_ne(i, j, V.nat_lt_of_succ_lt(i, j, hij), he)),
                  mat_row_swap_adj_i(r, M, i, hr, hi1)))))))
    case B.OrR{+hnk1}: swap_decomp.step3(r, M, i, j, k, hr, hij, hj, hki, hnk1, N.nat_trichotomy(k, j))

def swap_decomp.step1(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hij: N.NatLt(1n+i, j), +hj: N.NatLt(j, r),
  d1: B.POr<&2, &2, {k == i : Nat}, NatNe(k, i)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_adj(mat_swap_rows(mat_swap_adj(M, i), 1n+i, j), i), k)):
  match d1:
    case B.OrL{+hki}:
      +M1 = mat_swap_adj(M, i)
      +M2 = mat_swap_rows(M1, 1n+i, j)
      +hr1 = Equal.trans(Nat, mat_rows(M1), mat_rows(M), r, mat_swap_adj_rows(M, i), hr)
      +hr2 = Equal.trans(Nat, mat_rows(M2), mat_rows(M1), r,
        Equal.trans(Nat, mat_rows(M2), mat_rows(mat_set_row(M1, 1n+i, mat_row(M1, j))), mat_rows(M1),
          mat_set_row_rows(mat_set_row(M1, 1n+i, mat_row(M1, j)), j, mat_row(M1, 1n+i)),
          mat_set_row_rows(M1, 1n+i, mat_row(M1, j))), hr1)
      +hi1 = nat_lt_trans(1n+i, j, r, hij, hj)
      +hi = V.nat_lt_of_succ_lt(i, r, hi1)
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_adj(M2, i), k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, j), mat_row(mat_swap_adj(M2, i), k),
          Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, i, j), i), mat_row(M, j),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, j), t), k, i, hki),
            mat_row_swap_rows_i(r, M, i, j, hr, hi, he => nat_lt_ne(i, j, V.nat_lt_of_succ_lt(i, j, hij), he))),
          Equal.sym(V.QVec(), mat_row(mat_swap_adj(M2, i), k), mat_row(M, j),
            Equal.trans(V.QVec(), mat_row(mat_swap_adj(M2, i), k), mat_row(mat_swap_adj(M2, i), i), mat_row(M, j),
              Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_adj(M2, i), t), k, i, hki),
              Equal.trans(V.QVec(), mat_row(mat_swap_adj(M2, i), i), mat_row(M2, 1n+i), mat_row(M, j),
                mat_row_swap_adj_i(r, M2, i, hr2, hi1),
                Equal.trans(V.QVec(), mat_row(M2, 1n+i), mat_row(M1, j), mat_row(M, j),
                  mat_row_swap_rows_i(r, M1, 1n+i, j, hr1, hi1, he => nat_lt_ne(1n+i, j, hij, he)),
                  mat_row_swap_adj_other(M, i, j,
                    he => nat_lt_ne(i, j, V.nat_lt_of_succ_lt(i, j, hij), Equal.sym(Nat, j, i, he)),
                    he => nat_lt_ne(1n+i, j, hij, Equal.sym(Nat, j, 1n+i, he)))))))))
    case B.OrR{+hnki}: swap_decomp.step2(r, M, i, j, k, hr, hij, hj, hnki, N.nat_trichotomy(k, 1n+i))

def swap_decomp.row(+e: SwapDecompEnv, +k: Nat, _: N.NatLt(k, SwapDecompEnv.r(e))) ->
  V.qvec_eq(mat_row(SwapDecompEnv.lhs(e), k), mat_row(SwapDecompEnv.rhs(e), k)):
  match e:
    case MkSwapDecompEnv{r, c, M, i, j, hm, hij, hj}:
      swap_decomp.step1(r, M, i, j, k, mat_shape_rows(r, c, M, hm), hij, hj, N.nat_trichotomy(k, i))

def mat_swap_rows_decomp(+r: Nat, +c: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  +hm: Mat.mat_shape(r, c, M), +hij: N.NatLt(1n+i, j), +hj: N.NatLt(j, r)) ->
  Mat.mat_eq(mat_swap_rows(M, i, j), mat_swap_adj(mat_swap_rows(mat_swap_adj(M, i), 1n+i, j), i)):
  +hi1 = nat_lt_trans(1n+i, j, r, hij, hj)
  +hi = V.nat_lt_of_succ_lt(i, r, hi1)
  +hm1 = mat_shape_swap_adj(r, c, M, i, hm)
  +hm2 = mat_shape_swap_rows(r, c, mat_swap_adj(M, i), 1n+i, j, hm1, hi1, hj)
  mat_eq_of_rows_eq(~SwapDecompEnv, ~SwapDecompEnv.r, ~SwapDecompEnv.c, ~SwapDecompEnv.lhs, ~SwapDecompEnv.rhs,
    ~swap_decomp.row, MkSwapDecompEnv{r, c, M, i, j, hm, hij, hj},
    mat_shape_swap_rows(r, c, M, i, j, hm, hi, hj),
    mat_shape_swap_adj(r, c, mat_swap_rows(mat_swap_adj(M, i), 1n+i, j), i, hm2))

# General swap of two rows `i < j` negates determinant (induction on `d` where `j = 1 + i + d`):
def mat_det_n_swap_lt(+d: Nat, +n: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  +hm: Mat.mat_shape(n, n, M), +hd: {1n+Nat.add(i, d) == j : Nat}, +hj: N.NatLt(j, n)) ->
  B.Q.eq(mat_det_n(n, mat_swap_rows(M, i, j)), B.Q.neg(mat_det_n(n, M))):
  match d hd:
    case 0n hd0:
      +heq_j = Equal.trans(Nat, 1n+i, 1n+Nat.add(i, 0n), j,
        Equal.cong(Nat, Nat, t => 1n+t, i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, N.nat_add_zero_r(i))), hd0)
      +hi1 = nat_lt_rew_l(j, 1n+i, n, Equal.sym(Nat, 1n+i, j, heq_j), hj)
      +hsw = mat_swap_rows_eq_adj(n, n, M, i, hm, hi1)
      B.Q.eq_trans(mat_det_n(n, mat_swap_rows(M, i, j)), mat_det_n(n, mat_swap_rows(M, i, 1n+i)), B.Q.neg(mat_det_n(n, M)),
        q_eq_of_eq(mat_det_n(n, mat_swap_rows(M, i, j)), mat_det_n(n, mat_swap_rows(M, i, 1n+i)),
          Equal.cong(Nat, B.Q, t => mat_det_n(n, mat_swap_rows(M, i, t)), j, 1n+i, Equal.sym(Nat, 1n+i, j, heq_j))),
        B.Q.eq_trans(mat_det_n(n, mat_swap_rows(M, i, 1n+i)), mat_det_n(n, mat_swap_adj(M, i)), B.Q.neg(mat_det_n(n, M)),
          mat_det_n_congr(n, mat_swap_rows(M, i, 1n+i), mat_swap_adj(M, i), hsw),
          mat_det_n_swap_adj(n, M, i, mat_shape_rows(n, n, M, hm), hi1)))
    case 1n+d1 hd1:
      +hd_next = Equal.trans(Nat, 1n+Nat.add(1n+i, d1), 1n+Nat.add(i, 1n+d1), j,
        Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(i, d1), Nat.add(i, 1n+d1),
          Equal.sym(Nat, Nat.add(i, 1n+d1), 1n+Nat.add(i, d1), N.nat_add_succ_r(i, d1))), hd1)
      +hij = {B.ExIntro{d1, hd_next} : N.NatLt(1n+i, j)}
      +hi1 = nat_lt_trans(1n+i, j, n, hij, hj)
      +M1 = mat_swap_adj(M, i)
      +hm1 = mat_shape_swap_adj(n, n, M, i, hm)
      +M2 = mat_swap_rows(M1, 1n+i, j)
      +hm2 = mat_shape_swap_rows(n, n, M1, 1n+i, j, hm1, hi1, hj)
      +hdec = mat_swap_rows_decomp(n, n, M, i, j, hm, hij, hj)
      +h1 = mat_det_n_congr(n, mat_swap_rows(M, i, j), mat_swap_adj(M2, i), hdec)
      +h2 = mat_det_n_swap_adj(n, M2, i, mat_shape_rows(n, n, M2, hm2), hi1)
      +h3 = mat_det_n_swap_lt(d1, n, M1, 1n+i, j, hm1, hd_next, hj)
      +h4 = mat_det_n_swap_adj(n, M, i, mat_shape_rows(n, n, M, hm), hi1)
      # -(-(-det(M))) == -det(M)
      +hstep = B.Q.eq_trans(
        mat_det_n(n, mat_swap_adj(M2, i)),
        B.Q.neg(mat_det_n(n, M2)),
        B.Q.neg(mat_det_n(n, M)),
        h2,
        B.Q.eq_trans(B.Q.neg(mat_det_n(n, M2)), B.Q.neg(B.Q.neg(mat_det_n(n, M1))), B.Q.neg(mat_det_n(n, M)),
          B.Q.neg_congr(mat_det_n(n, M2), B.Q.neg(mat_det_n(n, M1)), h3),
          B.Q.eq_trans(B.Q.neg(B.Q.neg(mat_det_n(n, M1))), mat_det_n(n, M1), B.Q.neg(mat_det_n(n, M)),
            B.Q.neg_neg(mat_det_n(n, M1)), h4)))
      B.Q.eq_trans(mat_det_n(n, mat_swap_rows(M, i, j)), mat_det_n(n, mat_swap_adj(M2, i)), B.Q.neg(mat_det_n(n, M)), h1, hstep)

def mat_det_swap_rows.go(+n: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  +hm: Mat.mat_shape(n, n, M), +hi: N.NatLt(i, n), +hj: N.NatLt(j, n),
  hne: B.Not({i == j : Nat}),
  tri: B.POr<&2, &2, {i == j : Nat}, B.POr<&2, &2, N.NatLt(i, j), N.NatLt(j, i)>>) ->
  B.Q.eq(mat_det_n(n, mat_swap_rows(M, i, j)), B.Q.neg(mat_det_n(n, M))):
  match tri:
    case B.OrL{he}: B.Empty.elim(B.Q.eq(mat_det_n(n, mat_swap_rows(M, i, j)), B.Q.neg(mat_det_n(n, M))), hne(he))
    case B.OrR{B.OrL{B.ExIntro{+d, hd}}}: mat_det_n_swap_lt(d, n, M, i, j, hm, hd, hj)
    case B.OrR{B.OrR{B.ExIntro{+d, hd}}}:
      B.Q.eq_trans(mat_det_n(n, mat_swap_rows(M, i, j)), mat_det_n(n, mat_swap_rows(M, j, i)), B.Q.neg(mat_det_n(n, M)),
        mat_det_n_congr(n, mat_swap_rows(M, i, j), mat_swap_rows(M, j, i), mat_swap_rows_sym(n, n, M, i, j, hm, hi, hj)),
        mat_det_n_swap_lt(d, n, M, j, i, hm, hd, hi))

# Arbitrary Row Swap Law: swapping distinct rows `i != j` negates `mat_det`.
def mat_det_swap_rows(+n: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  +hm: Mat.mat_shape(n, n, M), +hi: N.NatLt(i, n), +hj: N.NatLt(j, n),
  hne: B.Not({i == j : Nat})) ->
  B.Q.eq(mat_det(mat_swap_rows(M, i, j)), B.Q.neg(mat_det(M))):
  +hsw = mat_shape_swap_rows(n, n, M, i, j, hm, hi, hj)
  B.Q.eq_trans(mat_det(mat_swap_rows(M, i, j)), mat_det_n(n, mat_swap_rows(M, i, j)), B.Q.neg(mat_det(M)),
    q_eq_of_eq(mat_det(mat_swap_rows(M, i, j)), mat_det_n(n, mat_swap_rows(M, i, j)),
      mat_det_eq_n(n, mat_swap_rows(M, i, j), hsw)),
    B.Q.eq_trans(mat_det_n(n, mat_swap_rows(M, i, j)), B.Q.neg(mat_det_n(n, M)), B.Q.neg(mat_det(M)),
      mat_det_swap_rows.go(n, M, i, j, hm, hi, hj, hne, N.nat_trichotomy(i, j)),
      B.Q.neg_congr(mat_det_n(n, M), mat_det(M),
        q_eq_of_eq(mat_det_n(n, M), mat_det(M), Equal.sym(B.Q, mat_det(M), mat_det_n(n, M), mat_det_eq_n(n, M, hm))))))

# Duplicate-Row Law: equal rows `i != j` force `mat_det(M) == 0`.
type DupSwapEnv is Data:
  MkDupSwapEnv{r: Nat, c: Nat, M: V.QMat(), i: Nat, j: Nat, hm: Mat.mat_shape(r, c, M),
    hi: N.NatLt(i, r), hj: N.NatLt(j, r), hdup: V.qvec_eq(mat_row(M, i), mat_row(M, j))}

def DupSwapEnv.r(+e: DupSwapEnv) -> Nat:
  match e:
    case MkDupSwapEnv{r, _, _, _, _, _, _, _, _}: r

def DupSwapEnv.c(+e: DupSwapEnv) -> Nat:
  match e:
    case MkDupSwapEnv{_, c, _, _, _, _, _, _, _}: c

def DupSwapEnv.lhs(+e: DupSwapEnv) -> V.QMat():
  match e:
    case MkDupSwapEnv{_, _, M, i, j, _, _, _, _}: mat_swap_rows(M, i, j)

def DupSwapEnv.rhs(+e: DupSwapEnv) -> V.QMat():
  match e:
    case MkDupSwapEnv{_, _, M, _, _, _, _, _, _}: M

def dup_swap.step3(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hj: N.NatLt(j, r), +hdup: V.qvec_eq(mat_row(M, i), mat_row(M, j)),
  +hki: NatNe(k, i), d2: B.POr<&2, &2, {k == j : Nat}, NatNe(k, j)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(M, k)):
  match d2:
    case B.OrL{+hkj}:
      V.qvec_eq_trans(mat_row(mat_swap_rows(M, i, j), k), mat_row(M, i), mat_row(M, k),
        V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(M, i),
          Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, i, j), j), mat_row(M, i),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, j), t), k, j, hkj),
            mat_row_swap_rows_j(r, M, i, j, hr, hj))),
        V.qvec_eq_trans(mat_row(M, i), mat_row(M, j), mat_row(M, k), hdup,
          V.qvec_eq_of_eq(mat_row(M, j), mat_row(M, k), Equal.cong(Nat, V.QVec(), t => mat_row(M, t), j, k, Equal.sym(Nat, k, j, hkj)))))
    case B.OrR{+hnkj}:
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(M, k),
        mat_row_swap_rows_other(M, i, j, k, he => nat_ne_to_not(k, i, hki, he), he => nat_ne_to_not(k, j, hnkj, he)))

def dup_swap.step2(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hi: N.NatLt(i, r), +hj: N.NatLt(j, r),
  +hdup: V.qvec_eq(mat_row(M, i), mat_row(M, j)), +hij: NatNe(i, j),
  d1: B.POr<&2, &2, {k == i : Nat}, NatNe(k, i)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(M, k)):
  match d1:
    case B.OrL{+hki}:
      V.qvec_eq_trans(mat_row(mat_swap_rows(M, i, j), k), mat_row(M, j), mat_row(M, k),
        V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(M, j),
          Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, i, j), i), mat_row(M, j),
            Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, j), t), k, i, hki),
            mat_row_swap_rows_i(r, M, i, j, hr, hi, he => nat_ne_to_not(i, j, hij, he)))),
        V.qvec_eq_trans(mat_row(M, j), mat_row(M, i), mat_row(M, k), V.qvec_eq_sym(mat_row(M, i), mat_row(M, j), hdup),
          V.qvec_eq_of_eq(mat_row(M, i), mat_row(M, k), Equal.cong(Nat, V.QVec(), t => mat_row(M, t), i, k, Equal.sym(Nat, k, i, hki)))))
    case B.OrR{+hnki}: dup_swap.step3(r, M, i, j, k, hr, hj, hdup, hnki, N.nat_trichotomy(k, j))

def dup_swap.step1(+r: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat,
  +hr: {mat_rows(M) == r : Nat}, +hi: N.NatLt(i, r), +hj: N.NatLt(j, r),
  +hdup: V.qvec_eq(mat_row(M, i), mat_row(M, j)),
  dij: B.POr<&2, &2, {i == j : Nat}, NatNe(i, j)>) ->
  V.qvec_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(M, k)):
  match dij:
    case B.OrL{+he}:
      V.qvec_eq_of_eq(mat_row(mat_swap_rows(M, i, j), k), mat_row(M, k),
        Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, i, i), k), mat_row(M, k),
          Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, t), k), j, i, Equal.sym(Nat, i, j, he)),
          Equal.cong(V.QMat(), V.QVec(), t => mat_row(t, k), mat_swap_rows(M, i, i), M,
            Equal.trans(V.QMat(), mat_set_row(mat_set_row(M, i, mat_row(M, i)), i, mat_row(M, i)),
              mat_set_row(M, i, mat_row(M, i)), M,
              Equal.cong(V.QMat(), V.QMat(), t => mat_set_row(t, i, mat_row(M, i)),
                mat_set_row(M, i, mat_row(M, i)), M, mat_set_row_self(M, i)),
              mat_set_row_self(M, i)))))
    case B.OrR{+hij}: dup_swap.step2(r, M, i, j, k, hr, hi, hj, hdup, hij, N.nat_trichotomy(k, i))

def dup_swap.row(+e: DupSwapEnv, +k: Nat, _: N.NatLt(k, DupSwapEnv.r(e))) ->
  V.qvec_eq(mat_row(DupSwapEnv.lhs(e), k), mat_row(DupSwapEnv.rhs(e), k)):
  match e:
    case MkDupSwapEnv{r, c, M, i, j, hm, hi, hj, hdup}:
      dup_swap.step1(r, M, i, j, k, mat_shape_rows(r, c, M, hm), hi, hj, hdup, N.nat_trichotomy(i, j))

def mat_det_dup_row_zero(+n: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  +hm: Mat.mat_shape(n, n, M), +hi: N.NatLt(i, n), +hj: N.NatLt(j, n),
  hne: B.Not({i == j : Nat}), +hdup: V.qvec_eq(mat_row(M, i), mat_row(M, j))) ->
  B.Q.eq(mat_det(M), B.Q.zero()):
  +hsw_eq = mat_eq_of_rows_eq(~DupSwapEnv, ~DupSwapEnv.r, ~DupSwapEnv.c, ~DupSwapEnv.lhs, ~DupSwapEnv.rhs,
    ~dup_swap.row, MkDupSwapEnv{n, n, M, i, j, hm, hi, hj, hdup},
    mat_shape_swap_rows(n, n, M, i, j, hm, hi, hj), hm)
  +hneg = B.Q.eq_trans(mat_det(M), mat_det(mat_swap_rows(M, i, j)), B.Q.neg(mat_det(M)),
    B.Q.eq_sym(mat_det(mat_swap_rows(M, i, j)), mat_det(M), mat_det_congr(mat_swap_rows(M, i, j), M, hsw_eq)),
    mat_det_swap_rows(n, M, i, j, hm, hi, hj, hne))
  V.q_eq_neg_imp_zero(mat_det(M), hneg)

# Row-Multiple Addition Law: adding `c * row_j` to `row_i` (`i != j`) leaves `mat_det` unchanged!
def mat_det_add_row_mul(+n: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +c: B.Q,
  +hm: Mat.mat_shape(n, n, M), +hi: N.NatLt(i, n), +hj: N.NatLt(j, n),
  hne: B.Not({i == j : Nat})) ->
  B.Q.eq(mat_det(mat_add_row_mul(M, i, j, c)), mat_det(M)):
  +hned = nat_ne_of_not(i, j, hne)
  +ri = mat_row(M, i)
  +rj = mat_row(M, j)
  +hri = mat_row_len(n, n, M, hm, i, hi)
  +hrj = mat_row_len(n, n, M, hm, j, hj)
  +hcrj = Equal.trans(Nat, V.qvec_len(V.qvec_scale(c, rj)), V.qvec_len(rj), n, V.qvec_scale_len(c, rj), hrj)
  +hlen_eq = Equal.trans(Nat, V.qvec_len(ri), n, V.qvec_len(V.qvec_scale(c, rj)), hri, Equal.sym(Nat, V.qvec_len(V.qvec_scale(c, rj)), n, hcrj))
  +hsum_len = Equal.trans(Nat, V.qvec_len(V.qvec_add(ri, V.qvec_scale(c, rj))), V.qvec_len(ri), n, V.qvec_add_len(ri, V.qvec_scale(c, rj), hlen_eq), hri)
  +hadd_shape = mat_shape_set_row(n, n, M, i, V.qvec_add(ri, V.qvec_scale(c, rj)), hm, hsum_len)
  +hdup_mat = mat_set_row(M, i, rj)
  +hdup_shape = mat_shape_set_row(n, n, M, i, rj, hm, hrj)
  +hr = mat_shape_rows(n, n, M, hm)
  +hrow_i = mat_row_set_row_eq(n, M, i, rj, hr, hi)
  +hrow_j = mat_row_set_row_ne(M, i, j, rj, he => nat_ne_to_not(i, j, hned, he))
  +hdup = V.qvec_eq_of_eq(mat_row(hdup_mat, i), mat_row(hdup_mat, j),
    Equal.trans(V.QVec(), mat_row(hdup_mat, i), rj, mat_row(hdup_mat, j),
      hrow_i, Equal.sym(V.QVec(), mat_row(hdup_mat, j), rj, hrow_j)))
  +hd0 = B.Q.eq_trans(mat_det_n(n, hdup_mat), mat_det(hdup_mat), B.Q.zero(),
    q_eq_of_eq(mat_det_n(n, hdup_mat), mat_det(hdup_mat),
      Equal.sym(B.Q, mat_det(hdup_mat), mat_det_n(n, hdup_mat), mat_det_eq_n(n, hdup_mat, hdup_shape))),
    mat_det_dup_row_zero(n, hdup_mat, i, j, hdup_shape, hi, hj, he => nat_ne_to_not(i, j, hned, he), hdup))
  +h1 = q_eq_of_eq(mat_det(mat_add_row_mul(M, i, j, c)), mat_det_n(n, mat_add_row_mul(M, i, j, c)),
    mat_det_eq_n(n, mat_add_row_mul(M, i, j, c), hadd_shape))
  +h2 = mat_det_go_row_add(n, n, 0n, M, i, ri, V.qvec_scale(c, rj), hr, hi, hlen_eq)
  +h3 = B.Q.add_congr(
    mat_det_n(n, mat_set_row(M, i, ri)), mat_det(M),
    mat_det_n(n, mat_set_row(M, i, V.qvec_scale(c, rj))), B.Q.zero(),
    q_eq_of_eq(mat_det_n(n, mat_set_row(M, i, ri)), mat_det(M),
      Equal.trans(B.Q, mat_det_n(n, mat_set_row(M, i, ri)), mat_det_n(n, M), mat_det(M),
        Equal.cong(V.QMat(), B.Q, t => mat_det_n(n, t), mat_set_row(M, i, ri), M, mat_set_row_self(M, i)),
        Equal.sym(B.Q, mat_det(M), mat_det_n(n, M), mat_det_eq_n(n, M, hm)))),
    B.Q.eq_trans(mat_det_n(n, mat_set_row(M, i, V.qvec_scale(c, rj))), B.Q.mul(c, mat_det_n(n, hdup_mat)), B.Q.zero(),
      mat_det_go_scale_row(n, n, 0n, M, i, rj, c, hr, hi),
      B.Q.eq_trans(B.Q.mul(c, mat_det_n(n, hdup_mat)), B.Q.mul(c, B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(c, mat_det_n(n, hdup_mat), B.Q.zero(), hd0), B.Q.mul_zero_r(c))))
  B.Q.eq_trans(mat_det(mat_add_row_mul(M, i, j, c)), B.Q.add(mat_det(M), B.Q.zero()), mat_det(M),
    B.Q.eq_trans(mat_det(mat_add_row_mul(M, i, j, c)),
      B.Q.add(mat_det_n(n, mat_set_row(M, i, ri)), mat_det_n(n, mat_set_row(M, i, V.qvec_scale(c, rj)))),
      B.Q.add(mat_det(M), B.Q.zero()),
      B.Q.eq_trans(mat_det(mat_add_row_mul(M, i, j, c)), mat_det_n(n, mat_add_row_mul(M, i, j, c)),
        B.Q.add(mat_det_n(n, mat_set_row(M, i, ri)), mat_det_n(n, mat_set_row(M, i, V.qvec_scale(c, rj)))), h1, h2),
      h3),
    B.Q.add_zero_r(mat_det(M)))

# --- 3e. Column-0 Zero Law, Row-0 Lincomb Vanishing & Elementary Matrices ---

def mat_col0_drop_col_succ(+M: V.QMat(), +j: Nat) ->
  {V.mat_col0(mat_drop_col(M, 1n+j)) == V.mat_col0(M) : V.QVec()}:
  match M:
    case Nil{}: {==}
    case Con{Nil{}, rest}:
      Equal.cong(V.QVec(), V.QVec(), t => Con{B.Q.zero(), t},
        V.mat_col0(mat_drop_col(rest, 1n+j)), V.mat_col0(rest), mat_col0_drop_col_succ(rest, j))
    case Con{Con{+x, _}, rest}:
      Equal.cong(V.QVec(), V.QVec(), t => Con{x, t},
        V.mat_col0(mat_drop_col(rest, 1n+j)), V.mat_col0(rest), mat_col0_drop_col_succ(rest, j))

def mat_col0_at0(+M: V.QMat()) -> {V.qvec_head(V.mat_col0(M)) == Mat.mat_at(M, 0n, 0n) : B.Q}:
  match M:
    case Nil{}: {==}
    case Con{Nil{}, _}: {==}
    case Con{Con{_, _}, _}: {==}

def mat_col0_drop_row0(+M: V.QMat()) -> {V.mat_col0(mat_drop_row(M, 0n)) == V.qvec_tail(V.mat_col0(M)) : V.QVec()}:
  match M:
    case Nil{}: {==}
    case Con{_, _}: {==}

def all_zero_head(+v: V.QVec(), hz: V.AllZero(v)) -> B.Q.eq(V.qvec_head(v), B.Q.zero()):
  match v hz:
    case Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Con{_, _} B.AndIntro{hx, _}: hx

def all_zero_tail(+v: V.QVec(), hz: V.AllZero(v)) -> V.AllZero(V.qvec_tail(v)):
  match v hz:
    case Nil{} _: Unit{}
    case Con{_, _} B.AndIntro{_, hr}: hr

# If column 0 below row 0 is all zero, the tail sum `j >= 1` vanishes!
def mat_det_col0_zero_tail(+m: Nat, +rem: Nat, +j: Nat, +M: V.QMat(),
  +hbelow: V.AllZero(V.mat_col0(mat_drop_row(M, 0n)))) ->
  B.Q.eq(mat_det_go(2n+m, rem, 1n+j, M), B.Q.zero()):
  match m rem:
    case _ 0n: B.Q.eq_refl(B.Q.zero())
    case 0n 1n+r1:
      +sub = mat_minor(M, 0n, 1n+j)
      +hsub_c0 = V.all_zero_rew(V.mat_col0(mat_drop_row(M, 0n)), V.mat_col0(sub),
        Equal.sym(V.QVec(), V.mat_col0(sub), V.mat_col0(mat_drop_row(M, 0n)),
          mat_col0_drop_col_succ(mat_drop_row(M, 0n), j)), hbelow)
      +hsub00 = B.Q.eq_trans(Mat.mat_at(sub, 0n, 0n), V.qvec_head(V.mat_col0(sub)), B.Q.zero(),
        q_eq_of_eq(Mat.mat_at(sub, 0n, 0n), V.qvec_head(V.mat_col0(sub)),
          Equal.sym(B.Q, V.qvec_head(V.mat_col0(sub)), Mat.mat_at(sub, 0n, 0n), mat_col0_at0(sub))),
        all_zero_head(V.mat_col0(sub), hsub_c0))
      # mat_det_n(1n, sub) = 1 * (sub[0,0] * 1) + 0 == 0
      +hsub_det0 = B.Q.eq_trans(
        B.Q.add(B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(sub, 0n, 0n), B.Q.one())), B.Q.zero()),
        B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(sub, 0n, 0n), B.Q.one())), B.Q.zero(),
        B.Q.add_zero_r(B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(sub, 0n, 0n), B.Q.one()))),
        B.Q.eq_trans(B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(sub, 0n, 0n), B.Q.one())),
          B.Q.mul(Mat.mat_at(sub, 0n, 0n), B.Q.one()), B.Q.zero(),
          B.Q.mul_one_l(B.Q.mul(Mat.mat_at(sub, 0n, 0n), B.Q.one())),
          B.Q.eq_trans(B.Q.mul(Mat.mat_at(sub, 0n, 0n), B.Q.one()), Mat.mat_at(sub, 0n, 0n), B.Q.zero(),
            B.Q.mul_one_r(Mat.mat_at(sub, 0n, 0n)), hsub00)))
      +a0 = Mat.mat_at(M, 0n, 1n+j)
      +hterm0 = B.Q.eq_trans(
        B.Q.mul(alt_sign(1n+j), B.Q.mul(a0, mat_det_n(1n, sub))),
        B.Q.mul(alt_sign(1n+j), B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(alt_sign(1n+j), B.Q.mul(a0, mat_det_n(1n, sub)), B.Q.zero(),
          B.Q.eq_trans(B.Q.mul(a0, mat_det_n(1n, sub)), B.Q.mul(a0, B.Q.zero()), B.Q.zero(),
            B.Q.mul_congr_r(a0, mat_det_n(1n, sub), B.Q.zero(), hsub_det0), B.Q.mul_zero_r(a0))),
        B.Q.mul_zero_r(alt_sign(1n+j)))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(1n+j), B.Q.mul(a0, mat_det_n(1n, sub))), mat_det_go(2n, r1, 2n+j, M)),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(alt_sign(1n+j), B.Q.mul(a0, mat_det_n(1n, sub))), B.Q.zero(),
          mat_det_go(2n, r1, 2n+j, M), B.Q.zero(), hterm0, mat_det_col0_zero_tail(0n, r1, 1n+j, M, hbelow)),
        B.Q.add_zero_r(B.Q.zero()))
    case 1n+m1 1n+r1:
      +sub = mat_minor(M, 0n, 1n+j)
      +hsub_c0 = V.all_zero_rew(V.mat_col0(mat_drop_row(M, 0n)), V.mat_col0(sub),
        Equal.sym(V.QVec(), V.mat_col0(sub), V.mat_col0(mat_drop_row(M, 0n)),
          mat_col0_drop_col_succ(mat_drop_row(M, 0n), j)), hbelow)
      +hsub00 = B.Q.eq_trans(Mat.mat_at(sub, 0n, 0n), V.qvec_head(V.mat_col0(sub)), B.Q.zero(),
        q_eq_of_eq(Mat.mat_at(sub, 0n, 0n), V.qvec_head(V.mat_col0(sub)),
          Equal.sym(B.Q, V.qvec_head(V.mat_col0(sub)), Mat.mat_at(sub, 0n, 0n), mat_col0_at0(sub))),
        all_zero_head(V.mat_col0(sub), hsub_c0))
      +hsub_below = V.all_zero_rew(V.qvec_tail(V.mat_col0(sub)), V.mat_col0(mat_drop_row(sub, 0n)),
        Equal.sym(V.QVec(), V.mat_col0(mat_drop_row(sub, 0n)), V.qvec_tail(V.mat_col0(sub)), mat_col0_drop_row0(sub)),
        all_zero_tail(V.mat_col0(sub), hsub_c0))
      +dsub0 = mat_det_n(1n+m1, mat_minor(sub, 0n, 0n))
      +hsub_head0 = B.Q.eq_trans(
        B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(sub, 0n, 0n), dsub0)),
        B.Q.mul(Mat.mat_at(sub, 0n, 0n), dsub0), B.Q.zero(),
        B.Q.mul_one_l(B.Q.mul(Mat.mat_at(sub, 0n, 0n), dsub0)),
        B.Q.eq_trans(B.Q.mul(Mat.mat_at(sub, 0n, 0n), dsub0), B.Q.mul(B.Q.zero(), dsub0), B.Q.zero(),
          B.Q.mul_congr(Mat.mat_at(sub, 0n, 0n), B.Q.zero(), dsub0, dsub0, hsub00, B.Q.eq_refl(dsub0)),
          B.Q.mul_zero_l(dsub0)))
      +hsub_tail0 = mat_det_col0_zero_tail(m1, 1n+m1, 0n, sub, hsub_below)
      +hsub_det0 = B.Q.eq_trans(
        B.Q.add(B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(sub, 0n, 0n), dsub0)), mat_det_go(2n+m1, 1n+m1, 1n, sub)),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(sub, 0n, 0n), dsub0)), B.Q.zero(),
          mat_det_go(2n+m1, 1n+m1, 1n, sub), B.Q.zero(), hsub_head0, hsub_tail0),
        B.Q.add_zero_r(B.Q.zero()))
      +a0 = Mat.mat_at(M, 0n, 1n+j)
      +hterm0 = B.Q.eq_trans(
        B.Q.mul(alt_sign(1n+j), B.Q.mul(a0, mat_det_n(2n+m1, sub))),
        B.Q.mul(alt_sign(1n+j), B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(alt_sign(1n+j), B.Q.mul(a0, mat_det_n(2n+m1, sub)), B.Q.zero(),
          B.Q.eq_trans(B.Q.mul(a0, mat_det_n(2n+m1, sub)), B.Q.mul(a0, B.Q.zero()), B.Q.zero(),
            B.Q.mul_congr_r(a0, mat_det_n(2n+m1, sub), B.Q.zero(), hsub_det0), B.Q.mul_zero_r(a0))),
        B.Q.mul_zero_r(alt_sign(1n+j)))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(1n+j), B.Q.mul(a0, mat_det_n(2n+m1, sub))), mat_det_go(3n+m1, r1, 2n+j, M)),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(alt_sign(1n+j), B.Q.mul(a0, mat_det_n(2n+m1, sub))), B.Q.zero(),
          mat_det_go(3n+m1, r1, 2n+j, M), B.Q.zero(), hterm0, mat_det_col0_zero_tail(1n+m1, r1, 1n+j, M, hbelow)),
        B.Q.add_zero_r(B.Q.zero()))

def mat_det_n_col0_zero_below(+m: Nat, +M: V.QMat(),
  +hbelow: V.AllZero(V.mat_col0(mat_drop_row(M, 0n)))) ->
  B.Q.eq(mat_det_n(1n+m, M), B.Q.mul(Mat.mat_at(M, 0n, 0n), mat_det_n(m, mat_minor(M, 0n, 0n)))):
  match m:
    case 0n:
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(M, 0n, 0n), B.Q.one())), B.Q.zero()),
        B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(M, 0n, 0n), B.Q.one())),
        B.Q.mul(Mat.mat_at(M, 0n, 0n), B.Q.one()),
        B.Q.add_zero_r(B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(M, 0n, 0n), B.Q.one()))),
        B.Q.mul_one_l(B.Q.mul(Mat.mat_at(M, 0n, 0n), B.Q.one())))
    case 1n+m1:
      +d0 = mat_det_n(1n+m1, mat_minor(M, 0n, 0n))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(M, 0n, 0n), d0)), mat_det_go(2n+m1, 1n+m1, 1n, M)),
        B.Q.add(B.Q.mul(Mat.mat_at(M, 0n, 0n), d0), B.Q.zero()),
        B.Q.mul(Mat.mat_at(M, 0n, 0n), d0),
        B.Q.add_congr(
          B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(M, 0n, 0n), d0)), B.Q.mul(Mat.mat_at(M, 0n, 0n), d0),
          mat_det_go(2n+m1, 1n+m1, 1n, M), B.Q.zero(),
          B.Q.mul_one_l(B.Q.mul(Mat.mat_at(M, 0n, 0n), d0)),
          mat_det_col0_zero_tail(m1, 1n+m1, 0n, M, hbelow)),
        B.Q.add_zero_r(B.Q.mul(Mat.mat_at(M, 0n, 0n), d0)))

def mat_det_n_zero_col0(+m: Nat, +M: V.QMat(), +hz: V.AllZero(V.mat_col0(M))) ->
  B.Q.eq(mat_det_n(1n+m, M), B.Q.zero()):
  +h00 = B.Q.eq_trans(Mat.mat_at(M, 0n, 0n), V.qvec_head(V.mat_col0(M)), B.Q.zero(),
    q_eq_of_eq(Mat.mat_at(M, 0n, 0n), V.qvec_head(V.mat_col0(M)),
      Equal.sym(B.Q, V.qvec_head(V.mat_col0(M)), Mat.mat_at(M, 0n, 0n), mat_col0_at0(M))),
    all_zero_head(V.mat_col0(M), hz))
  +hbelow = V.all_zero_rew(V.qvec_tail(V.mat_col0(M)), V.mat_col0(mat_drop_row(M, 0n)),
    Equal.sym(V.QVec(), V.mat_col0(mat_drop_row(M, 0n)), V.qvec_tail(V.mat_col0(M)), mat_col0_drop_row0(M)),
    all_zero_tail(V.mat_col0(M), hz))
  +d0 = mat_det_n(m, mat_minor(M, 0n, 0n))
  B.Q.eq_trans(mat_det_n(1n+m, M), B.Q.mul(Mat.mat_at(M, 0n, 0n), d0), B.Q.zero(),
    mat_det_n_col0_zero_below(m, M, hbelow),
    B.Q.eq_trans(B.Q.mul(Mat.mat_at(M, 0n, 0n), d0), B.Q.mul(B.Q.zero(), d0), B.Q.zero(),
      B.Q.mul_congr(Mat.mat_at(M, 0n, 0n), B.Q.zero(), d0, d0, h00, B.Q.eq_refl(d0)),
      B.Q.mul_zero_l(d0)))

# Row-0 equal to a linear combination of the tail rows `rest` has determinant 0!
def mat_det_n_row0_lincomb_go(+m: Nat, +rest: V.QMat(), +hrest: Mat.mat_shape(m, 1n+m, rest),
  +rem: Nat, +k: Nat, +cs: V.QVec(), +sub: V.QMat(),
  +esub: {sub == mat_drop(k, rest) : V.QMat()},
  +hk: N.NatLe(Nat.add(k, rem), m),
  hcs: {V.qvec_len(cs) == rem : Nat}, hsub: Mat.mat_shape(rem, 1n+m, sub)) ->
  B.Q.eq(mat_det_n(1n+m, Con{V.qvec_lincomb(1n+m, cs, sub), rest}), B.Q.zero()):
  match rem cs sub hcs hsub:
    case 0n Nil{} Nil{} _ _:
      mat_det_go_zero_row(1n+m, 1n+m, 0n, Con{V.qvec_zero(1n+m), rest}, 0n, V.qvec_zero(1n+m),
        Equal.cong(Nat, Nat, t => 1n+t, mat_rows(rest), m, mat_shape_rows(m, 1n+m, rest, hrest)),
        nat_lt_zero_succ(m), V.qvec_zero_all_zero(1n+m))
    case 0n Con{_, cr} _ h0 _:
      B.Empty.elim(B.Q.eq(mat_det_n(1n+m, Con{V.qvec_lincomb(1n+m, cs, sub), rest}), B.Q.zero()),
        N.nat_succ_ne_zero(V.qvec_len(cr), h0))
    case 0n _ Con{_, sr} _ B.AndIntro{h0, _}:
      B.Empty.elim(B.Q.eq(mat_det_n(1n+m, Con{V.qvec_lincomb(1n+m, cs, sub), rest}), B.Q.zero()),
        N.nat_succ_ne_zero(mat_rows(sr), h0))
    case 1n+r1 Nil{} _ h0 _:
      B.Empty.elim(B.Q.eq(mat_det_n(1n+m, Con{V.qvec_zero(1n+m), rest}), B.Q.zero()), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 _ Nil{} _ B.AndIntro{h0, _}:
      B.Empty.elim(B.Q.eq(mat_det_n(1n+m, Con{V.qvec_lincomb(1n+m, cs, Nil{}), rest}), B.Q.zero()), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+c, +cr} Con{+b, +sr} hc1 B.AndIntro{hs1, B.AndIntro{+hb_len, +hsr}}:
      +hlc = V.qvec_lincomb(1n+m, cr, sr)
      +hlc_len = V.qvec_lincomb_len(1n+m, cr, sr, hsr)
      +hcb_len = Equal.trans(Nat, V.qvec_len(V.qvec_scale(c, b)), V.qvec_len(b), 1n+m, V.qvec_scale_len(c, b), hb_len)
      +hlen_eq = Equal.trans(Nat, V.qvec_len(V.qvec_scale(c, b)), 1n+m, V.qvec_len(hlc), hcb_len, Equal.sym(Nat, V.qvec_len(hlc), 1n+m, hlc_len))
      +hM_rows = Equal.cong(Nat, Nat, t => 1n+t, mat_rows(rest), m, mat_shape_rows(m, 1n+m, rest, hrest))
      +hM_b = {B.AndIntro{hM_rows, B.AndIntro{hb_len, mat_shape_all_len(m, 1n+m, rest, hrest)}} : Mat.mat_shape(1n+m, 1n+m, Con{b, rest})}
      +hk_lt = nat_lt_of_add_succ_le(k, r1, m, hk)
      +hb_eq = mat_eq_of_at.head_row(rest, k, b, sr, esub)
      +hdup0 = B.Q.eq_trans(
        mat_det_n(1n+m, Con{b, rest}), mat_det(Con{b, rest}), B.Q.zero(),
        q_eq_of_eq(mat_det_n(1n+m, Con{b, rest}), mat_det(Con{b, rest}),
          Equal.sym(B.Q, mat_det(Con{b, rest}), mat_det_n(1n+m, Con{b, rest}), mat_det_eq_n(1n+m, Con{b, rest}, hM_b))),
        mat_det_dup_row_zero(1n+m, Con{b, rest}, 0n, 1n+k, hM_b, nat_lt_zero_succ(m), nat_lt_succ_mono(k, m, hk_lt),
          he => N.nat_zero_ne_succ(k, he), V.qvec_eq_of_eq(b, mat_row(rest, k), hb_eq)))
      +h1 = mat_det_go_row_add(1n+m, 1n+m, 0n, Con{b, rest}, 0n, V.qvec_scale(c, b), hlc, hM_rows, nat_lt_zero_succ(m), hlen_eq)
      +h2 = B.Q.eq_trans(mat_det_n(1n+m, Con{V.qvec_scale(c, b), rest}), B.Q.mul(c, mat_det_n(1n+m, Con{b, rest})), B.Q.zero(),
        mat_det_go_scale_row(1n+m, 1n+m, 0n, Con{b, rest}, 0n, b, c, hM_rows, nat_lt_zero_succ(m)),
        B.Q.eq_trans(B.Q.mul(c, mat_det_n(1n+m, Con{b, rest})), B.Q.mul(c, B.Q.zero()), B.Q.zero(),
          B.Q.mul_congr_r(c, mat_det_n(1n+m, Con{b, rest}), B.Q.zero(), hdup0), B.Q.mul_zero_r(c)))
      +h3 = mat_det_n_row0_lincomb_go(m, rest, hrest, r1, 1n+k, cr, sr,
        mat_eq_of_at.tail_rows(rest, k, b, sr, esub), nat_le_shift_succ(k, r1, m, hk),
        N.nat_succ_inj(V.qvec_len(cr), r1, hc1),
        B.AndIntro{N.nat_succ_inj(mat_rows(sr), r1, hs1), hsr})
      B.Q.eq_trans(
        mat_det_n(1n+m, Con{V.qvec_add(V.qvec_scale(c, b), hlc), rest}),
        B.Q.add(mat_det_n(1n+m, Con{V.qvec_scale(c, b), rest}), mat_det_n(1n+m, Con{hlc, rest})),
        B.Q.zero(), h1,
        B.Q.eq_trans(
          B.Q.add(mat_det_n(1n+m, Con{V.qvec_scale(c, b), rest}), mat_det_n(1n+m, Con{hlc, rest})),
          B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
          B.Q.add_congr(mat_det_n(1n+m, Con{V.qvec_scale(c, b), rest}), B.Q.zero(),
            mat_det_n(1n+m, Con{hlc, rest}), B.Q.zero(), h2, h3),
          B.Q.add_zero_r(B.Q.zero())))

def mat_det_n_row0_lincomb_zero(+m: Nat, +cs: V.QVec(), +rest: V.QMat(),
  hcs: {V.qvec_len(cs) == m : Nat}, +hrest: Mat.mat_shape(m, 1n+m, rest)) ->
  B.Q.eq(mat_det_n(1n+m, Con{V.qvec_lincomb(1n+m, cs, rest), rest}), B.Q.zero()):
  mat_det_n_row0_lincomb_go(m, rest, hrest, m, 0n, cs, rest, {==}, N.nat_le_refl(m), hcs, hrest)

# --- Unit Lower-Triangular Elimination Matrix `mat_elim_lower` & Swap Matrix `mat_swap_mat` ---

def mat_elim_lower.go(+m: Nat, cs: V.QVec(), +idx: Nat) -> V.QMat():
  match cs:
    case Nil{}: Nil{}
    case Con{c, rest}: Con{Con{c, Mat.qvec_basis(m, idx)}, mat_elim_lower.go(m, rest, 1n+idx)}

def mat_elim_lower(+m: Nat, cs: V.QVec()) -> V.QMat():
  Con{Mat.qvec_basis(1n+m, 0n), mat_elim_lower.go(m, cs, 0n)}

def mat_elim_lower_go_shape(+m: Nat, +rem: Nat, +cs: V.QVec(), +idx: Nat,
  hcs: {V.qvec_len(cs) == rem : Nat}) -> Mat.mat_shape(rem, 1n+m, mat_elim_lower.go(m, cs, idx)):
  match rem cs hcs:
    case 0n Nil{} _: B.AndIntro{{==}, Unit{}}
    case 0n Con{_, cr} h0: B.Empty.elim(Mat.mat_shape(0n, 1n+m, mat_elim_lower.go(m, cs, idx)), N.nat_succ_ne_zero(V.qvec_len(cr), h0))
    case 1n+r1 Nil{} h0: B.Empty.elim(Mat.mat_shape(1n+r1, 1n+m, Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+c, +cr} h1:
      +ih = mat_elim_lower_go_shape(m, r1, cr, 1n+idx, N.nat_succ_inj(V.qvec_len(cr), r1, h1))
      B.AndIntro{
        Equal.cong(Nat, Nat, t => 1n+t, mat_rows(mat_elim_lower.go(m, cr, 1n+idx)), r1,
          mat_shape_rows(r1, 1n+m, mat_elim_lower.go(m, cr, 1n+idx), ih)),
        B.AndIntro{
          Equal.cong(Nat, Nat, t => 1n+t, V.qvec_len(Mat.qvec_basis(m, idx)), m, Mat.qvec_basis_len(m, idx)),
          mat_shape_all_len(r1, 1n+m, mat_elim_lower.go(m, cr, 1n+idx), ih)}}

def mat_shape_elim_lower(+m: Nat, +cs: V.QVec(), hcs: {V.qvec_len(cs) == m : Nat}) ->
  Mat.mat_shape(1n+m, 1n+m, mat_elim_lower(m, cs)):
  +hs = mat_elim_lower_go_shape(m, m, cs, 0n, hcs)
  B.AndIntro{
    Equal.cong(Nat, Nat, t => 1n+t, mat_rows(mat_elim_lower.go(m, cs, 0n)), m, mat_shape_rows(m, 1n+m, mat_elim_lower.go(m, cs, 0n), hs)),
    B.AndIntro{Mat.qvec_basis_len(1n+m, 0n), mat_shape_all_len(m, 1n+m, mat_elim_lower.go(m, cs, 0n), hs)}}

def mat_elim_lower_drop_col0(+m: Nat, +rem: Nat, +cs: V.QVec(), +idx: Nat,
  hcs: {V.qvec_len(cs) == rem : Nat}) ->
  {mat_drop_col(mat_elim_lower.go(m, cs, idx), 0n) == Mat.mat_id.go(m, rem, idx) : V.QMat()}:
  match rem cs hcs:
    case 0n Nil{} _: {==}
    case 0n Con{_, cr} h0: B.Empty.elim({mat_drop_col(mat_elim_lower.go(m, cs, idx), 0n) == Nil{} : V.QMat()}, N.nat_succ_ne_zero(V.qvec_len(cr), h0))
    case 1n+r1 Nil{} h0: B.Empty.elim({Nil{} == Mat.mat_id.go(m, 1n+r1, idx) : V.QMat()}, N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{_, cr} h1:
      Equal.cong(V.QMat(), V.QMat(), t => Con{Mat.qvec_basis(m, idx), t},
        mat_drop_col(mat_elim_lower.go(m, cr, 1n+idx), 0n), Mat.mat_id.go(m, r1, 1n+idx),
        mat_elim_lower_drop_col0(m, r1, cr, 1n+idx, N.nat_succ_inj(V.qvec_len(cr), r1, h1)))

def mat_det_go_row0_e0_tail(+m: Nat, +rem: Nat, +j: Nat, +rest: V.QMat()) ->
  B.Q.eq(mat_det_go(1n+m, rem, 1n+j, Con{Mat.qvec_basis(1n+m, 0n), rest}), B.Q.zero()):
  match rem:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+r1:
      +hz = q_eq_of_eq(V.qvec_at(V.qvec_zero(m), j), B.Q.zero(), qvec_at_zero(m, j))
      +d = mat_det_n(m, mat_drop_col(rest, 1n+j))
      +hterm0 = B.Q.eq_trans(
        B.Q.mul(alt_sign(1n+j), B.Q.mul(V.qvec_at(V.qvec_zero(m), j), d)),
        B.Q.mul(alt_sign(1n+j), B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(alt_sign(1n+j), B.Q.mul(V.qvec_at(V.qvec_zero(m), j), d), B.Q.zero(),
          B.Q.eq_trans(B.Q.mul(V.qvec_at(V.qvec_zero(m), j), d), B.Q.mul(B.Q.zero(), d), B.Q.zero(),
            B.Q.mul_congr(V.qvec_at(V.qvec_zero(m), j), B.Q.zero(), d, d, hz, B.Q.eq_refl(d)), B.Q.mul_zero_l(d))),
        B.Q.mul_zero_r(alt_sign(1n+j)))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(1n+j), B.Q.mul(V.qvec_at(V.qvec_zero(m), j), d)),
          mat_det_go(1n+m, r1, 2n+j, Con{Mat.qvec_basis(1n+m, 0n), rest})),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(alt_sign(1n+j), B.Q.mul(V.qvec_at(V.qvec_zero(m), j), d)), B.Q.zero(),
          mat_det_go(1n+m, r1, 2n+j, Con{Mat.qvec_basis(1n+m, 0n), rest}), B.Q.zero(),
          hterm0, mat_det_go_row0_e0_tail(m, r1, 1n+j, rest)),
        B.Q.add_zero_r(B.Q.zero()))

# Determinant of `mat_elim_lower` is 1, and determinant of its transpose is 1!
def mat_det_elim_lower(+m: Nat, +cs: V.QVec(), +hcs: {V.qvec_len(cs) == m : Nat}) ->
  B.Q.eq(mat_det(mat_elim_lower(m, cs)), B.Q.one()):
  +L = mat_elim_lower(m, cs)
  +hL = mat_shape_elim_lower(m, cs, hcs)
  +hmin = Equal.cong(V.QMat(), B.Q, t => mat_det_n(m, t),
    mat_minor(L, 0n, 0n), Mat.mat_id(m), mat_elim_lower_drop_col0(m, m, cs, 0n, hcs))
  +hhead = B.Q.eq_trans(
    B.Q.mul(B.Q.one(), B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(L, 0n, 0n)))),
    mat_det_n(m, mat_minor(L, 0n, 0n)), B.Q.one(),
    B.Q.eq_trans(B.Q.mul(B.Q.one(), B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(L, 0n, 0n)))),
      B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(L, 0n, 0n))), mat_det_n(m, mat_minor(L, 0n, 0n)),
      B.Q.mul_one_l(B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(L, 0n, 0n)))),
      B.Q.mul_one_l(mat_det_n(m, mat_minor(L, 0n, 0n)))),
    B.Q.eq_trans(mat_det_n(m, mat_minor(L, 0n, 0n)), mat_det_n(m, Mat.mat_id(m)), B.Q.one(),
      q_eq_of_eq(mat_det_n(m, mat_minor(L, 0n, 0n)), mat_det_n(m, Mat.mat_id(m)), hmin), mat_det_n_id(m)))
  B.Q.eq_trans(mat_det(L), mat_det_n(1n+m, L), B.Q.one(),
    q_eq_of_eq(mat_det(L), mat_det_n(1n+m, L), mat_det_eq_n(1n+m, L, hL)),
    B.Q.eq_trans(
      B.Q.add(B.Q.mul(B.Q.one(), B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(L, 0n, 0n)))),
        mat_det_go(1n+m, m, 1n, L)),
      B.Q.add(B.Q.one(), B.Q.zero()), B.Q.one(),
      B.Q.add_congr(
        B.Q.mul(B.Q.one(), B.Q.mul(B.Q.one(), mat_det_n(m, mat_minor(L, 0n, 0n)))), B.Q.one(),
        mat_det_go(1n+m, m, 1n, L), B.Q.zero(),
        hhead, mat_det_go_row0_e0_tail(m, m, 0n, mat_elim_lower.go(m, cs, 0n))),
      B.Q.add_zero_r(B.Q.one())))

def mat_det_elim_lower_transpose(+m: Nat, +cs: V.QVec(), +hcs: {V.qvec_len(cs) == m : Nat}) ->
  B.Q.eq(mat_det(Mat.mat_transpose(1n+m, mat_elim_lower(m, cs))), B.Q.one()):
  +L = mat_elim_lower(m, cs)
  +hL = mat_shape_elim_lower(m, cs, hcs)
  +Lt = Mat.mat_transpose(1n+m, L)
  +hLt = Mat.mat_shape_transpose(1n+m, 1n+m, L, hL)
  # Column 0 of Lt is row 0 of L = Con{1, qvec_zero(m)}!
  +hcol0_eq = Mat.mat_col0_transpose_cons(1n+m, Mat.qvec_basis(1n+m, 0n), mat_elim_lower.go(m, cs, 0n), Mat.qvec_basis_len(1n+m, 0n))
  +hbelow_eq = Equal.trans(V.QVec(), V.mat_col0(mat_drop_row(Lt, 0n)), V.qvec_tail(V.mat_col0(Lt)), V.qvec_zero(m),
    mat_col0_drop_row0(Lt),
    Equal.cong(V.QVec(), V.QVec(), t => V.qvec_tail(t), V.mat_col0(Lt), Mat.qvec_basis(1n+m, 0n), hcol0_eq))
  +hbelow = V.all_zero_rew(V.qvec_zero(m), V.mat_col0(mat_drop_row(Lt, 0n)),
    Equal.sym(V.QVec(), V.mat_col0(mat_drop_row(Lt, 0n)), V.qvec_zero(m), hbelow_eq), V.qvec_zero_all_zero(m))
  # Minor (0, 0) of Lt == (minor(L, 0, 0))^T == id(m)^T == id(m)!
  +hmin_eq = Mat.mat_eq_trans(
    mat_minor(Lt, 0n, 0n), Mat.mat_transpose(m, mat_minor(L, 0n, 0n)), Mat.mat_id(m),
    mat_minor_transpose(m, m, L, hL, 0n, 0n, nat_lt_zero_succ(m), nat_lt_zero_succ(m)),
    Mat.mat_eq_trans(Mat.mat_transpose(m, mat_minor(L, 0n, 0n)), Mat.mat_transpose(m, Mat.mat_id(m)), Mat.mat_id(m),
      Mat.mat_eq_of_eq(Mat.mat_transpose(m, mat_minor(L, 0n, 0n)), Mat.mat_transpose(m, Mat.mat_id(m)),
        Equal.cong(V.QMat(), V.QMat(), t => Mat.mat_transpose(m, t), mat_minor(L, 0n, 0n), Mat.mat_id(m),
          mat_elim_lower_drop_col0(m, m, cs, 0n, hcs))),
      mat_transpose_id(m)))
  +h00 = q_eq_of_eq(Mat.mat_at(Lt, 0n, 0n), B.Q.one(),
    Mat.mat_at_transpose(1n+m, L, mat_shape_all_len(1n+m, 1n+m, L, hL), 0n, 0n))
  B.Q.eq_trans(mat_det(Lt), mat_det_n(1n+m, Lt), B.Q.one(),
    q_eq_of_eq(mat_det(Lt), mat_det_n(1n+m, Lt), mat_det_eq_n(1n+m, Lt, hLt)),
    B.Q.eq_trans(mat_det_n(1n+m, Lt), B.Q.mul(Mat.mat_at(Lt, 0n, 0n), mat_det_n(m, mat_minor(Lt, 0n, 0n))), B.Q.one(),
      mat_det_n_col0_zero_below(m, Lt, hbelow),
      B.Q.eq_trans(B.Q.mul(Mat.mat_at(Lt, 0n, 0n), mat_det_n(m, mat_minor(Lt, 0n, 0n))), B.Q.mul(B.Q.one(), B.Q.one()), B.Q.one(),
        B.Q.mul_congr(Mat.mat_at(Lt, 0n, 0n), B.Q.one(), mat_det_n(m, mat_minor(Lt, 0n, 0n)), B.Q.one(), h00,
          B.Q.eq_trans(mat_det_n(m, mat_minor(Lt, 0n, 0n)), mat_det_n(m, Mat.mat_id(m)), B.Q.one(),
            mat_det_n_congr(m, mat_minor(Lt, 0n, 0n), Mat.mat_id(m), hmin_eq), mat_det_n_id(m))),
        B.Q.mul_one_l(B.Q.one()))))

# Sequential row-0 addition `mat_apply_elim(M, k, cs)` preserves determinant and equals `mat_elim_lower(cs) * M`!
def mat_apply_elim_rows.go(cs: V.QVec(), +M: V.QMat(), +k: Nat) -> V.QMat():
  match cs:
    case Nil{}: M
    case Con{c, rest}: mat_apply_elim_rows.go(rest, mat_add_row_mul(M, 1n+k, 0n, c), 1n+k)

def mat_apply_elim_rows(+M: V.QMat(), +k: Nat, cs: V.QVec()) -> V.QMat():
  mat_apply_elim_rows.go(cs, M, k)

def mat_shape_add_row_mul(+r: Nat, +cols: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +c: B.Q,
  +hm: Mat.mat_shape(r, cols, M), +hi: N.NatLt(i, r), +hj: N.NatLt(j, r)) ->
  Mat.mat_shape(r, cols, mat_add_row_mul(M, i, j, c)):
  +hri = mat_row_len(r, cols, M, hm, i, hi)
  +hrj = mat_row_len(r, cols, M, hm, j, hj)
  +hcrj = Equal.trans(Nat, V.qvec_len(V.qvec_scale(c, mat_row(M, j))), V.qvec_len(mat_row(M, j)), cols,
    V.qvec_scale_len(c, mat_row(M, j)), hrj)
  +hlen = Equal.trans(Nat, V.qvec_len(mat_row(M, i)), cols, V.qvec_len(V.qvec_scale(c, mat_row(M, j))),
    hri, Equal.sym(Nat, V.qvec_len(V.qvec_scale(c, mat_row(M, j))), cols, hcrj))
  mat_shape_set_row(r, cols, M, i, V.qvec_add(mat_row(M, i), V.qvec_scale(c, mat_row(M, j))), hm,
    Equal.trans(Nat, V.qvec_len(V.qvec_add(mat_row(M, i), V.qvec_scale(c, mat_row(M, j)))), V.qvec_len(mat_row(M, i)), cols,
      V.qvec_add_len(mat_row(M, i), V.qvec_scale(c, mat_row(M, j)), hlen), hri))

def mat_shape_apply_elim_rows(+m: Nat, +cols: Nat, +rem: Nat, +k: Nat, +cs: V.QVec(), +M: V.QMat(),
  +hcs: {V.qvec_len(cs) == rem : Nat}, +hk: N.NatLe(Nat.add(k, rem), m),
  +hm: Mat.mat_shape(1n+m, cols, M)) -> Mat.mat_shape(1n+m, cols, mat_apply_elim_rows(M, k, cs)):
  match rem cs hcs:
    case 0n Nil{} _: hm
    case 0n Con{_, cr} h0: B.Empty.elim(Mat.mat_shape(1n+m, cols, mat_apply_elim_rows(M, k, cs)), N.nat_succ_ne_zero(V.qvec_len(cr), h0))
    case 1n+r1 Nil{} h0: B.Empty.elim(Mat.mat_shape(1n+m, cols, M), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+c, +cr} h1:
      +hk_lt = nat_lt_of_add_succ_le(k, r1, m, hk)
      +hm1 = mat_shape_add_row_mul(1n+m, cols, M, 1n+k, 0n, c, hm, nat_lt_succ_mono(k, m, hk_lt), nat_lt_zero_succ(m))
      mat_shape_apply_elim_rows(m, cols, r1, 1n+k, cr, mat_add_row_mul(M, 1n+k, 0n, c),
        N.nat_succ_inj(V.qvec_len(cr), r1, h1), nat_le_shift_succ(k, r1, m, hk), hm1)

def mat_det_apply_elim_rows(+m: Nat, +rem: Nat, +k: Nat, +cs: V.QVec(), +M: V.QMat(),
  +hcs: {V.qvec_len(cs) == rem : Nat}, +hk: N.NatLe(Nat.add(k, rem), m),
  +hm: Mat.mat_shape(1n+m, 1n+m, M)) ->
  B.Q.eq(mat_det(mat_apply_elim_rows(M, k, cs)), mat_det(M)):
  match rem cs hcs:
    case 0n Nil{} _: B.Q.eq_refl(mat_det(M))
    case 0n Con{_, cr} h0: B.Empty.elim(B.Q.eq(mat_det(mat_apply_elim_rows(M, k, cs)), mat_det(M)), N.nat_succ_ne_zero(V.qvec_len(cr), h0))
    case 1n+r1 Nil{} h0: B.Empty.elim(B.Q.eq(mat_det(M), mat_det(M)), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+c, +cr} h1:
      +hk_lt = nat_lt_of_add_succ_le(k, r1, m, hk)
      +M1 = mat_add_row_mul(M, 1n+k, 0n, c)
      +hm1 = mat_shape_add_row_mul(1n+m, 1n+m, M, 1n+k, 0n, c, hm, nat_lt_succ_mono(k, m, hk_lt), nat_lt_zero_succ(m))
      B.Q.eq_trans(mat_det(mat_apply_elim_rows(M1, 1n+k, cr)), mat_det(M1), mat_det(M),
        mat_det_apply_elim_rows(m, r1, 1n+k, cr, M1, N.nat_succ_inj(V.qvec_len(cr), r1, h1), nat_le_shift_succ(k, r1, m, hk), hm1),
        mat_det_add_row_mul(1n+m, M, 1n+k, 0n, c, hm, nat_lt_succ_mono(k, m, hk_lt), nat_lt_zero_succ(m),
          he => N.nat_succ_ne_zero(k, he)))

# Entrywise equivalence: `mat_elim_lower(m, cs) * M == mat_apply_elim_rows(M, 0n, cs)`!
def mat_row_apply_elim_0(+m: Nat, +cs: V.QVec(), +M: V.QMat(), +k: Nat) ->
  {mat_row(mat_apply_elim_rows(M, k, cs), 0n) == mat_row(M, 0n) : V.QVec()}:
  match cs:
    case Nil{}: {==}
    case Con{+c, +cr}:
      +M1 = mat_add_row_mul(M, 1n+k, 0n, c)
      Equal.trans(V.QVec(), mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 0n), mat_row(M1, 0n), mat_row(M, 0n),
        mat_row_apply_elim_0(m, cr, M1, 1n+k),
        mat_row_set_row_ne(M, 1n+k, 0n, V.qvec_add(mat_row(M, 1n+k), V.qvec_scale(c, mat_row(M, 0n))),
          he => N.nat_succ_ne_zero(k, he)))

def nat_lt_step(+a: Nat, +b: Nat, h: N.NatLt(a, b)) -> N.NatLt(a, 1n+b):
  nat_lt_trans(a, b, 1n+b, h, nat_lt_succ_self(b))

def mat_row_apply_elim_lt(+m: Nat, +cs: V.QVec(), +M: V.QMat(), +k: Nat, +idx: Nat, +hlt: N.NatLt(idx, k)) ->
  {mat_row(mat_apply_elim_rows(M, k, cs), 1n+idx) == mat_row(M, 1n+idx) : V.QVec()}:
  match cs:
    case Nil{}: {==}
    case Con{+c, +cr}:
      +M1 = mat_add_row_mul(M, 1n+k, 0n, c)
      Equal.trans(V.QVec(), mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 1n+idx), mat_row(M1, 1n+idx), mat_row(M, 1n+idx),
        mat_row_apply_elim_lt(m, cr, M1, 1n+k, idx, nat_lt_step(idx, k, hlt)),
        mat_row_set_row_ne(M, 1n+k, 1n+idx, V.qvec_add(mat_row(M, 1n+k), V.qvec_scale(c, mat_row(M, 0n))),
          he => nat_lt_ne(idx, k, hlt, Equal.sym(Nat, k, idx, N.nat_succ_inj(k, idx, he)))))

def mat_row_apply_elim_ge(+m: Nat, +rem: Nat, +M: V.QMat(), +k: Nat, +cs: V.QVec(), +d: Nat,
  +hr: {mat_rows(M) == 1n+m : Nat}, hcs: {V.qvec_len(cs) == rem : Nat},
  +hk: N.NatLe(Nat.add(k, rem), m), hd: N.NatLt(d, rem)) ->
  {mat_row(mat_apply_elim_rows(M, k, cs), 1n+Nat.add(k, d)) ==
   V.qvec_add(mat_row(M, 1n+Nat.add(k, d)), V.qvec_scale(V.qvec_at(cs, d), mat_row(M, 0n))) : V.QVec()}:
  match rem cs d hcs hd:
    case 0n _ _ _ hd0:
      B.Empty.elim({mat_row(mat_apply_elim_rows(M, k, cs), 1n+Nat.add(k, d)) ==
        V.qvec_add(mat_row(M, 1n+Nat.add(k, d)), V.qvec_scale(V.qvec_at(cs, d), mat_row(M, 0n))) : V.QVec()},
        nat_lt_zero(d, hd0))
    case 1n+r1 Nil{} _ h0 _:
      B.Empty.elim({mat_row(M, 1n+Nat.add(k, d)) == V.qvec_add(mat_row(M, 1n+Nat.add(k, d)), V.qvec_scale(B.Q.zero(), mat_row(M, 0n))) : V.QVec()},
        N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+c, +cr} 0n _ _:
      +M1 = mat_add_row_mul(M, 1n+k, 0n, c)
      +hk_lt = nat_lt_of_add_succ_le(k, r1, m, hk)
      +hz = N.nat_add_zero_r(k)
      +hstep = Equal.trans(V.QVec(),
        mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 1n+k),
        mat_row(M1, 1n+k),
        V.qvec_add(mat_row(M, 1n+k), V.qvec_scale(c, mat_row(M, 0n))),
        mat_row_apply_elim_lt(m, cr, M1, 1n+k, k, nat_lt_succ_self(k)),
        mat_row_set_row_eq(1n+m, M, 1n+k, V.qvec_add(mat_row(M, 1n+k), V.qvec_scale(c, mat_row(M, 0n))),
          hr, nat_lt_succ_mono(k, m, hk_lt)))
      Equal.trans(V.QVec(),
        mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 1n+Nat.add(k, 0n)),
        V.qvec_add(mat_row(M, 1n+k), V.qvec_scale(c, mat_row(M, 0n))),
        V.qvec_add(mat_row(M, 1n+Nat.add(k, 0n)), V.qvec_scale(c, mat_row(M, 0n))),
        Equal.trans(V.QVec(),
          mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 1n+Nat.add(k, 0n)),
          mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 1n+k),
          V.qvec_add(mat_row(M, 1n+k), V.qvec_scale(c, mat_row(M, 0n))),
          Equal.cong(Nat, V.QVec(), t => mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 1n+t), Nat.add(k, 0n), k, hz),
          hstep),
        Equal.cong(Nat, V.QVec(), t => V.qvec_add(mat_row(M, 1n+t), V.qvec_scale(c, mat_row(M, 0n))),
          k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, hz)))
    case 1n+r1 Con{+c, +cr} 1n+d1 h1 hd1:
      +M1 = mat_add_row_mul(M, 1n+k, 0n, c)
      +hr1 = Equal.trans(Nat, mat_rows(M1), mat_rows(M), 1n+m,
        mat_set_row_rows(M, 1n+k, V.qvec_add(mat_row(M, 1n+k), V.qvec_scale(c, mat_row(M, 0n)))), hr)
      +hidx = N.nat_add_succ_r(k, d1)
      +ih = mat_row_apply_elim_ge(m, r1, M1, 1n+k, cr, d1, hr1, N.nat_succ_inj(V.qvec_len(cr), r1, h1),
        nat_le_shift_succ(k, r1, m, hk), V.nat_lt_succ_inj(d1, r1, hd1))
      +hrow_m1 = mat_row_set_row_ne(M, 1n+k, 1n+(1n+Nat.add(k, d1)),
        V.qvec_add(mat_row(M, 1n+k), V.qvec_scale(c, mat_row(M, 0n))),
        he => nat_lt_ne(k, 1n+Nat.add(k, d1), B.ExIntro{d1, {==}}, N.nat_succ_inj(k, 1n+Nat.add(k, d1), he)))
      +hrow0_m1 = mat_row_set_row_ne(M, 1n+k, 0n,
        V.qvec_add(mat_row(M, 1n+k), V.qvec_scale(c, mat_row(M, 0n))), he => N.nat_succ_ne_zero(k, he))
      +hstep = Equal.trans(V.QVec(),
        mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 2n+Nat.add(k, d1)),
        V.qvec_add(mat_row(M1, 2n+Nat.add(k, d1)), V.qvec_scale(V.qvec_at(cr, d1), mat_row(M1, 0n))),
        V.qvec_add(mat_row(M, 2n+Nat.add(k, d1)), V.qvec_scale(V.qvec_at(cr, d1), mat_row(M, 0n))),
        ih,
        Equal.trans(V.QVec(),
          V.qvec_add(mat_row(M1, 2n+Nat.add(k, d1)), V.qvec_scale(V.qvec_at(cr, d1), mat_row(M1, 0n))),
          V.qvec_add(mat_row(M, 2n+Nat.add(k, d1)), V.qvec_scale(V.qvec_at(cr, d1), mat_row(M1, 0n))),
          V.qvec_add(mat_row(M, 2n+Nat.add(k, d1)), V.qvec_scale(V.qvec_at(cr, d1), mat_row(M, 0n))),
          Equal.cong(V.QVec(), V.QVec(), t => V.qvec_add(t, V.qvec_scale(V.qvec_at(cr, d1), mat_row(M1, 0n))),
            mat_row(M1, 2n+Nat.add(k, d1)), mat_row(M, 2n+Nat.add(k, d1)), hrow_m1),
          Equal.cong(V.QVec(), V.QVec(), t => V.qvec_add(mat_row(M, 2n+Nat.add(k, d1)), V.qvec_scale(V.qvec_at(cr, d1), t)),
            mat_row(M1, 0n), mat_row(M, 0n), hrow0_m1)))
      Equal.trans(V.QVec(),
        mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 1n+Nat.add(k, 1n+d1)),
        V.qvec_add(mat_row(M, 2n+Nat.add(k, d1)), V.qvec_scale(V.qvec_at(cr, d1), mat_row(M, 0n))),
        V.qvec_add(mat_row(M, 1n+Nat.add(k, 1n+d1)), V.qvec_scale(V.qvec_at(cr, d1), mat_row(M, 0n))),
        Equal.trans(V.QVec(),
          mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 1n+Nat.add(k, 1n+d1)),
          mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 2n+Nat.add(k, d1)),
          V.qvec_add(mat_row(M, 2n+Nat.add(k, d1)), V.qvec_scale(V.qvec_at(cr, d1), mat_row(M, 0n))),
          Equal.cong(Nat, V.QVec(), t => mat_row(mat_apply_elim_rows(M1, 1n+k, cr), 1n+t), Nat.add(k, 1n+d1), 1n+Nat.add(k, d1), hidx),
          hstep),
        Equal.cong(Nat, V.QVec(), t => V.qvec_add(mat_row(M, 1n+t), V.qvec_scale(V.qvec_at(cr, d1), mat_row(M, 0n))),
          1n+Nat.add(k, d1), Nat.add(k, 1n+d1), Equal.sym(Nat, Nat.add(k, 1n+d1), 1n+Nat.add(k, d1), hidx)))

def mat_row_elim_lower_go(+m: Nat, +rem: Nat, +cs: V.QVec(), +idx: Nat, +i: Nat,
  hcs: {V.qvec_len(cs) == rem : Nat}, hi: N.NatLt(i, rem)) ->
  {mat_row(mat_elim_lower.go(m, cs, idx), i) == Con{V.qvec_at(cs, i), Mat.qvec_basis(m, Nat.add(idx, i))} : V.QVec()}:
  match rem cs i hcs hi:
    case 0n _ _ _ h0: B.Empty.elim({mat_row(mat_elim_lower.go(m, cs, idx), i) == Con{V.qvec_at(cs, i), Mat.qvec_basis(m, Nat.add(idx, i))} : V.QVec()}, nat_lt_zero(i, h0))
    case 1n+r1 Nil{} _ h0 _: B.Empty.elim({Nil{} == Con{B.Q.zero(), Mat.qvec_basis(m, Nat.add(idx, i))} : V.QVec()}, N.nat_zero_ne_succ(r1, h0))
    case 1n+_ Con{+c, _} 0n _ _:
      Equal.cong(Nat, V.QVec(), t => Con{c, Mat.qvec_basis(m, t)}, idx, Nat.add(idx, 0n),
        Equal.sym(Nat, Nat.add(idx, 0n), idx, N.nat_add_zero_r(idx)))
    case 1n+r1 Con{_, cr} 1n+i1 h1 hi1:
      Equal.trans(V.QVec(),
        mat_row(mat_elim_lower.go(m, cr, 1n+idx), i1),
        Con{V.qvec_at(cr, i1), Mat.qvec_basis(m, 1n+Nat.add(idx, i1))},
        Con{V.qvec_at(cr, i1), Mat.qvec_basis(m, Nat.add(idx, 1n+i1))},
        mat_row_elim_lower_go(m, r1, cr, 1n+idx, i1, N.nat_succ_inj(V.qvec_len(cr), r1, h1), V.nat_lt_succ_inj(i1, r1, hi1)),
        Equal.cong(Nat, V.QVec(), t => Con{V.qvec_at(cr, i1), Mat.qvec_basis(m, t)}, 1n+Nat.add(idx, i1), Nat.add(idx, 1n+i1),
          Equal.sym(Nat, Nat.add(idx, 1n+i1), 1n+Nat.add(idx, i1), N.nat_add_succ_r(idx, i1))))

type ElimMulEnv is Data:
  MkElimMulEnv{m: Nat, cols: Nat, cs: V.QVec(), M: V.QMat(), hcs: {V.qvec_len(cs) == m : Nat}, hm: Mat.mat_shape(1n+m, cols, M)}

def ElimMulEnv.r(+e: ElimMulEnv) -> Nat:
  match e:
    case MkElimMulEnv{m, _, _, _, _, _}: 1n+m

def ElimMulEnv.c(+e: ElimMulEnv) -> Nat:
  match e:
    case MkElimMulEnv{_, cols, _, _, _, _}: cols

def ElimMulEnv.lhs(+e: ElimMulEnv) -> V.QMat():
  match e:
    case MkElimMulEnv{m, cols, cs, M, _, _}: Mat.mat_mul(cols, mat_elim_lower(m, cs), M)

def ElimMulEnv.rhs(+e: ElimMulEnv) -> V.QMat():
  match e:
    case MkElimMulEnv{_, _, cs, M, _, _}: mat_apply_elim_rows(M, 0n, cs)

def qdot_cons_basis(+m: Nat, +c: B.Q, +i1: Nat, +v: V.QVec(), hv: {V.qvec_len(v) == 1n+m : Nat}) ->
  B.Q.eq(V.qdot(Con{c, Mat.qvec_basis(m, i1)}, v), B.Q.add(B.Q.mul(c, V.qvec_at(v, 0n)), V.qvec_at(v, 1n+i1))):
  match v hv:
    case Nil{} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.add(B.Q.mul(c, B.Q.zero()), B.Q.zero())), N.nat_zero_ne_succ(m, h0))
    case Con{+x, +xs} h1:
      B.Q.add_congr(B.Q.mul(c, x), B.Q.mul(c, x),
        V.qdot(Mat.qvec_basis(m, i1), xs), V.qvec_at(xs, i1),
        B.Q.eq_refl(B.Q.mul(c, x)), qdot_basis_l(m, i1, xs, N.nat_succ_inj(V.qvec_len(xs), m, h1)))

def mat_elim_lower_mul.entry(+e: ElimMulEnv, +i: Nat, +j: Nat,
  hi: N.NatLt(i, ElimMulEnv.r(e)), hj: N.NatLt(j, ElimMulEnv.c(e))) ->
  B.Q.eq(Mat.mat_at(ElimMulEnv.lhs(e), i, j), Mat.mat_at(ElimMulEnv.rhs(e), i, j)):
  match e i hi hj:
    case MkElimMulEnv{m, cols, cs, M, hcs, hm} 0n _ hj0:
      +Mt = Mat.mat_transpose(cols, M)
      +hmt = Mat.mat_shape_transpose(1n+m, cols, M, hm)
      +h1 = mat_at_mul_t(mat_elim_lower(m, cs), Mt, 0n, j)
      +h2 = qdot_basis_l(1n+m, 0n, mat_row(Mt, j), mat_row_len(cols, 1n+m, Mt, hmt, j, hj0))
      +h3 = q_eq_of_eq(V.qvec_at(mat_row(Mt, j), 0n), Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 0n, j),
        Equal.trans(B.Q, V.qvec_at(mat_row(Mt, j), 0n), Mat.mat_at(M, 0n, j), Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 0n, j),
          Equal.trans(B.Q, V.qvec_at(mat_row(Mt, j), 0n), Mat.mat_at(Mt, j, 0n), Mat.mat_at(M, 0n, j),
            Equal.sym(B.Q, Mat.mat_at(Mt, j, 0n), V.qvec_at(mat_row(Mt, j), 0n), mat_at_eq_row_at(Mt, j, 0n)),
            Mat.mat_at_transpose(cols, M, mat_shape_all_len(1n+m, cols, M, hm), j, 0n)),
          Equal.trans(B.Q, Mat.mat_at(M, 0n, j), V.qvec_at(mat_row(M, 0n), j), Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 0n, j),
            mat_at_eq_row_at(M, 0n, j),
            Equal.trans(B.Q, V.qvec_at(mat_row(M, 0n), j), V.qvec_at(mat_row(mat_apply_elim_rows(M, 0n, cs), 0n), j),
              Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 0n, j),
              Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, j), mat_row(M, 0n), mat_row(mat_apply_elim_rows(M, 0n, cs), 0n),
                Equal.sym(V.QVec(), mat_row(mat_apply_elim_rows(M, 0n, cs), 0n), mat_row(M, 0n), mat_row_apply_elim_0(m, cs, M, 0n))),
              Equal.sym(B.Q, Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 0n, j),
                V.qvec_at(mat_row(mat_apply_elim_rows(M, 0n, cs), 0n), j), mat_at_eq_row_at(mat_apply_elim_rows(M, 0n, cs), 0n, j))))))
      B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(cols, mat_elim_lower(m, cs), M), 0n, j),
        V.qdot(Mat.qvec_basis(1n+m, 0n), mat_row(Mt, j)), Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 0n, j),
        h1, B.Q.eq_trans(V.qdot(Mat.qvec_basis(1n+m, 0n), mat_row(Mt, j)), V.qvec_at(mat_row(Mt, j), 0n),
          Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 0n, j), h2, h3))
    case MkElimMulEnv{m, cols, cs, M, hcs, hm} 1n+i1 hi1 hj0:
      +hi1_m = V.nat_lt_succ_inj(i1, m, hi1)
      +Mt = Mat.mat_transpose(cols, M)
      +hmt = Mat.mat_shape_transpose(1n+m, cols, M, hm)
      +colj = mat_row(Mt, j)
      +hcolj_len = mat_row_len(cols, 1n+m, Mt, hmt, j, hj0)
      +h1 = mat_at_mul_t(mat_elim_lower(m, cs), Mt, 1n+i1, j)
      +hrowL = mat_row_elim_lower_go(m, m, cs, 0n, i1, hcs, hi1_m)
      +h2 = q_eq_of_eq(V.qdot(mat_row(mat_elim_lower.go(m, cs, 0n), i1), colj),
        V.qdot(Con{V.qvec_at(cs, i1), Mat.qvec_basis(m, i1)}, colj),
        Equal.cong(V.QVec(), B.Q, t => V.qdot(t, colj), mat_row(mat_elim_lower.go(m, cs, 0n), i1),
          Con{V.qvec_at(cs, i1), Mat.qvec_basis(m, i1)}, hrowL))
      # qdot(Con{c, basis(m, i1)}, colj) == c * colj[0] + colj[1+i1] == M[1+i1, j] + c * M[0, j]!
      +hcj = qdot_cons_basis(m, V.qvec_at(cs, i1), i1, colj, hcolj_len)
      +hcol0 = Equal.trans(B.Q, V.qvec_at(colj, 0n), Mat.mat_at(Mt, j, 0n), Mat.mat_at(M, 0n, j),
        Equal.sym(B.Q, Mat.mat_at(Mt, j, 0n), V.qvec_at(colj, 0n), mat_at_eq_row_at(Mt, j, 0n)),
        Mat.mat_at_transpose(cols, M, mat_shape_all_len(1n+m, cols, M, hm), j, 0n))
      +hcoli = Equal.trans(B.Q, V.qvec_at(colj, 1n+i1), Mat.mat_at(Mt, j, 1n+i1), Mat.mat_at(M, 1n+i1, j),
        Equal.sym(B.Q, Mat.mat_at(Mt, j, 1n+i1), V.qvec_at(colj, 1n+i1), mat_at_eq_row_at(Mt, j, 1n+i1)),
        Mat.mat_at_transpose(cols, M, mat_shape_all_len(1n+m, cols, M, hm), j, 1n+i1))
      +h3 = B.Q.eq_trans(
        B.Q.add(B.Q.mul(V.qvec_at(cs, i1), V.qvec_at(colj, 0n)), V.qvec_at(colj, 1n+i1)),
        B.Q.add(B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j)), Mat.mat_at(M, 1n+i1, j)),
        B.Q.add(Mat.mat_at(M, 1n+i1, j), B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j))),
        B.Q.add_congr(
          B.Q.mul(V.qvec_at(cs, i1), V.qvec_at(colj, 0n)), B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j)),
          V.qvec_at(colj, 1n+i1), Mat.mat_at(M, 1n+i1, j),
          B.Q.mul_congr_r(V.qvec_at(cs, i1), V.qvec_at(colj, 0n), Mat.mat_at(M, 0n, j), q_eq_of_eq(V.qvec_at(colj, 0n), Mat.mat_at(M, 0n, j), hcol0)),
          q_eq_of_eq(V.qvec_at(colj, 1n+i1), Mat.mat_at(M, 1n+i1, j), hcoli)),
        B.Q.add_comm(B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j)), Mat.mat_at(M, 1n+i1, j)))
      +hri_len = mat_row_len(1n+m, cols, M, hm, 1n+i1, nat_lt_succ_mono(i1, m, hi1_m))
      +hr0_len = mat_row_len(1n+m, cols, M, hm, 0n, nat_lt_zero_succ(m))
      +hcr0_len = Equal.trans(Nat, V.qvec_len(V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n))), V.qvec_len(mat_row(M, 0n)), cols,
        V.qvec_scale_len(V.qvec_at(cs, i1), mat_row(M, 0n)), hr0_len)
      +hlen_eq = Equal.trans(Nat, V.qvec_len(mat_row(M, 1n+i1)), cols, V.qvec_len(V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n))),
        hri_len, Equal.sym(Nat, V.qvec_len(V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n))), cols, hcr0_len))
      +hrow_rhs = mat_row_apply_elim_ge(m, m, M, 0n, cs, i1, mat_shape_rows(1n+m, cols, M, hm), hcs, N.nat_le_refl(m), hi1_m)
      +h4 = B.Q.eq_trans(
        Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 1n+i1, j),
        V.qvec_at(V.qvec_add(mat_row(M, 1n+i1), V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n))), j),
        B.Q.add(Mat.mat_at(M, 1n+i1, j), B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j))),
        q_eq_of_eq(Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 1n+i1, j),
          V.qvec_at(V.qvec_add(mat_row(M, 1n+i1), V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n))), j),
          Equal.trans(B.Q, Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 1n+i1, j),
            V.qvec_at(mat_row(mat_apply_elim_rows(M, 0n, cs), 1n+i1), j),
            V.qvec_at(V.qvec_add(mat_row(M, 1n+i1), V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n))), j),
            mat_at_eq_row_at(mat_apply_elim_rows(M, 0n, cs), 1n+i1, j),
            Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, j),
              mat_row(mat_apply_elim_rows(M, 0n, cs), 1n+i1),
              V.qvec_add(mat_row(M, 1n+i1), V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n))), hrow_rhs))),
        B.Q.eq_trans(
          V.qvec_at(V.qvec_add(mat_row(M, 1n+i1), V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n))), j),
          B.Q.add(V.qvec_at(mat_row(M, 1n+i1), j), V.qvec_at(V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n)), j)),
          B.Q.add(Mat.mat_at(M, 1n+i1, j), B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j))),
          qvec_at_add(mat_row(M, 1n+i1), V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n)), hlen_eq, j),
          B.Q.add_congr(
            V.qvec_at(mat_row(M, 1n+i1), j), Mat.mat_at(M, 1n+i1, j),
            V.qvec_at(V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n)), j), B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j)),
            q_eq_of_eq(V.qvec_at(mat_row(M, 1n+i1), j), Mat.mat_at(M, 1n+i1, j),
              Equal.sym(B.Q, Mat.mat_at(M, 1n+i1, j), V.qvec_at(mat_row(M, 1n+i1), j), mat_at_eq_row_at(M, 1n+i1, j))),
            B.Q.eq_trans(V.qvec_at(V.qvec_scale(V.qvec_at(cs, i1), mat_row(M, 0n)), j),
              B.Q.mul(V.qvec_at(cs, i1), V.qvec_at(mat_row(M, 0n), j)), B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j)),
              qvec_at_scale(V.qvec_at(cs, i1), mat_row(M, 0n), j),
              B.Q.mul_congr_r(V.qvec_at(cs, i1), V.qvec_at(mat_row(M, 0n), j), Mat.mat_at(M, 0n, j),
                q_eq_of_eq(V.qvec_at(mat_row(M, 0n), j), Mat.mat_at(M, 0n, j),
                  Equal.sym(B.Q, Mat.mat_at(M, 0n, j), V.qvec_at(mat_row(M, 0n), j), mat_at_eq_row_at(M, 0n, j))))))))
      B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(cols, mat_elim_lower(m, cs), M), 1n+i1, j),
        B.Q.add(Mat.mat_at(M, 1n+i1, j), B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j))),
        Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 1n+i1, j),
        B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(cols, mat_elim_lower(m, cs), M), 1n+i1, j),
          V.qdot(Con{V.qvec_at(cs, i1), Mat.qvec_basis(m, i1)}, colj),
          B.Q.add(Mat.mat_at(M, 1n+i1, j), B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j))),
          B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(cols, mat_elim_lower(m, cs), M), 1n+i1, j),
            V.qdot(mat_row(mat_elim_lower.go(m, cs, 0n), i1), colj),
            V.qdot(Con{V.qvec_at(cs, i1), Mat.qvec_basis(m, i1)}, colj), h1, h2),
          B.Q.eq_trans(V.qdot(Con{V.qvec_at(cs, i1), Mat.qvec_basis(m, i1)}, colj),
            B.Q.add(B.Q.mul(V.qvec_at(cs, i1), V.qvec_at(colj, 0n)), V.qvec_at(colj, 1n+i1)),
            B.Q.add(Mat.mat_at(M, 1n+i1, j), B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j))), hcj, h3)),
        B.Q.eq_sym(Mat.mat_at(mat_apply_elim_rows(M, 0n, cs), 1n+i1, j),
          B.Q.add(Mat.mat_at(M, 1n+i1, j), B.Q.mul(V.qvec_at(cs, i1), Mat.mat_at(M, 0n, j))), h4))

def mat_elim_lower_mul_eq(+m: Nat, +cols: Nat, +cs: V.QVec(), +M: V.QMat(),
  +hcs: {V.qvec_len(cs) == m : Nat}, +hm: Mat.mat_shape(1n+m, cols, M)) ->
  Mat.mat_eq(Mat.mat_mul(cols, mat_elim_lower(m, cs), M), mat_apply_elim_rows(M, 0n, cs)):
  mat_eq_of_at_lt(~ElimMulEnv, ~ElimMulEnv.r, ~ElimMulEnv.c, ~ElimMulEnv.lhs, ~ElimMulEnv.rhs,
    ~mat_elim_lower_mul.entry, MkElimMulEnv{m, cols, cs, M, hcs, hm},
    Mat.mat_shape_mul(1n+m, 1n+m, cols, mat_elim_lower(m, cs), M, mat_shape_elim_lower(m, cs, hcs), hm),
    mat_shape_apply_elim_rows(m, cols, m, 0n, cs, M, hcs, N.nat_le_refl(m), hm))

def mat_det_elim_lower_mul(+m: Nat, +cs: V.QVec(), +M: V.QMat(),
  +hcs: {V.qvec_len(cs) == m : Nat}, +hm: Mat.mat_shape(1n+m, 1n+m, M)) ->
  B.Q.eq(mat_det(Mat.mat_mul(1n+m, mat_elim_lower(m, cs), M)), mat_det(M)):
  B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, mat_elim_lower(m, cs), M)), mat_det(mat_apply_elim_rows(M, 0n, cs)), mat_det(M),
    mat_det_congr(Mat.mat_mul(1n+m, mat_elim_lower(m, cs), M), mat_apply_elim_rows(M, 0n, cs),
      mat_elim_lower_mul_eq(m, 1n+m, cs, M, hcs, hm)),
    mat_det_apply_elim_rows(m, m, 0n, cs, M, hcs, N.nat_le_refl(m), hm))

# Swap Matrix `mat_swap_mat(n, i, j) = mat_swap_rows(I_n, i, j)`:
def mat_swap_mat(+n: Nat, +i: Nat, +j: Nat) -> V.QMat():
  mat_swap_rows(Mat.mat_id(n), i, j)

def mat_shape_swap_mat(+n: Nat, +i: Nat, +j: Nat, +hi: N.NatLt(i, n), +hj: N.NatLt(j, n)) ->
  Mat.mat_shape(n, n, mat_swap_mat(n, i, j)):
  mat_shape_swap_rows(n, n, Mat.mat_id(n), i, j, Mat.mat_shape_id(n), hi, hj)

def mat_det_swap_mat(+n: Nat, +i: Nat, +j: Nat, +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), hne: B.Not({i == j : Nat})) ->
  B.Q.eq(mat_det(mat_swap_mat(n, i, j)), B.Q.neg_one()):
  B.Q.eq_trans(mat_det(mat_swap_mat(n, i, j)), B.Q.neg(mat_det(Mat.mat_id(n))), B.Q.neg_one(),
    mat_det_swap_rows(n, Mat.mat_id(n), i, j, Mat.mat_shape_id(n), hi, hj, hne),
    B.Q.neg_congr(mat_det(Mat.mat_id(n)), B.Q.one(), mat_det_id(n)))

type SwapMulEnv is Data:
  MkSwapMulEnv{r: Nat, c: Nat, M: V.QMat(), i: Nat, j: Nat, hm: Mat.mat_shape(r, c, M),
    hi: N.NatLt(i, r), hj: N.NatLt(j, r), hne: NatNe(i, j)}

def SwapMulEnv.r(+e: SwapMulEnv) -> Nat:
  match e:
    case MkSwapMulEnv{r, _, _, _, _, _, _, _, _}: r

def SwapMulEnv.c(+e: SwapMulEnv) -> Nat:
  match e:
    case MkSwapMulEnv{_, c, _, _, _, _, _, _, _}: c

def SwapMulEnv.lhs(+e: SwapMulEnv) -> V.QMat():
  match e:
    case MkSwapMulEnv{r, c, M, i, j, _, _, _, _}: Mat.mat_mul(c, mat_swap_mat(r, i, j), M)

def SwapMulEnv.rhs(+e: SwapMulEnv) -> V.QMat():
  match e:
    case MkSwapMulEnv{_, _, M, i, j, _, _, _, _}: mat_swap_rows(M, i, j)

def mat_at_mul_basis_row(+r: Nat, +c: Nat, +S: V.QMat(), +M: V.QMat(), +k: Nat, +idx: Nat, +col: Nat,
  +hm: Mat.mat_shape(r, c, M), +hcol: N.NatLt(col, c), +hrow: {mat_row(S, k) == Mat.qvec_basis(r, idx) : V.QVec()}) ->
  B.Q.eq(Mat.mat_at(Mat.mat_mul(c, S, M), k, col), Mat.mat_at(M, idx, col)):
  +Mt = Mat.mat_transpose(c, M)
  +hmt = Mat.mat_shape_transpose(r, c, M, hm)
  B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(c, S, M), k, col), V.qdot(Mat.qvec_basis(r, idx), mat_row(Mt, col)), Mat.mat_at(M, idx, col),
    B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(c, S, M), k, col), V.qdot(mat_row(S, k), mat_row(Mt, col)),
      V.qdot(Mat.qvec_basis(r, idx), mat_row(Mt, col)),
      mat_at_mul_t(S, Mt, k, col),
      q_eq_of_eq(V.qdot(mat_row(S, k), mat_row(Mt, col)), V.qdot(Mat.qvec_basis(r, idx), mat_row(Mt, col)),
        Equal.cong(V.QVec(), B.Q, t => V.qdot(t, mat_row(Mt, col)), mat_row(S, k), Mat.qvec_basis(r, idx), hrow))),
    B.Q.eq_trans(V.qdot(Mat.qvec_basis(r, idx), mat_row(Mt, col)), V.qvec_at(mat_row(Mt, col), idx), Mat.mat_at(M, idx, col),
      qdot_basis_l(r, idx, mat_row(Mt, col), mat_row_len(c, r, Mt, hmt, col, hcol)),
      q_eq_of_eq(V.qvec_at(mat_row(Mt, col), idx), Mat.mat_at(M, idx, col),
        Equal.trans(B.Q, V.qvec_at(mat_row(Mt, col), idx), Mat.mat_at(Mt, col, idx), Mat.mat_at(M, idx, col),
          Equal.sym(B.Q, Mat.mat_at(Mt, col, idx), V.qvec_at(mat_row(Mt, col), idx), mat_at_eq_row_at(Mt, col, idx)),
          Mat.mat_at_transpose(c, M, mat_shape_all_len(r, c, M, hm), col, idx)))))

def swap_mul.step2(+r: Nat, +c: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat, +col: Nat,
  +hm: Mat.mat_shape(r, c, M), +hi: N.NatLt(i, r), +hj: N.NatLt(j, r), +hcol: N.NatLt(col, c),
  +hk: N.NatLt(k, r), +hki: NatNe(k, i), d2: B.POr<&2, &2, {k == j : Nat}, NatNe(k, j)>) ->
  B.Q.eq(Mat.mat_at(Mat.mat_mul(c, mat_swap_mat(r, i, j), M), k, col), Mat.mat_at(mat_swap_rows(M, i, j), k, col)):
  match d2:
    case B.OrL{+hkj}:
      +hid = mat_shape_rows(r, r, Mat.mat_id(r), Mat.mat_shape_id(r))
      +hmr = mat_shape_rows(r, c, M, hm)
      +hsrow = Equal.trans(V.QVec(), mat_row(mat_swap_mat(r, i, j), k), mat_row(Mat.mat_id(r), i), Mat.qvec_basis(r, i),
        Equal.trans(V.QVec(), mat_row(mat_swap_mat(r, i, j), k), mat_row(mat_swap_mat(r, i, j), j), mat_row(Mat.mat_id(r), i),
          Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_mat(r, i, j), t), k, j, hkj),
          mat_row_swap_rows_j(r, Mat.mat_id(r), i, j, hid, hj)),
        mat_row_id(r, i, hi))
      +hrhs = Equal.trans(B.Q, Mat.mat_at(mat_swap_rows(M, i, j), k, col), V.qvec_at(mat_row(mat_swap_rows(M, i, j), k), col),
        Mat.mat_at(M, i, col),
        mat_at_eq_row_at(mat_swap_rows(M, i, j), k, col),
        Equal.trans(B.Q, V.qvec_at(mat_row(mat_swap_rows(M, i, j), k), col), V.qvec_at(mat_row(M, i), col), Mat.mat_at(M, i, col),
          Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, col), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, i),
            Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, i, j), j), mat_row(M, i),
              Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, j), t), k, j, hkj),
              mat_row_swap_rows_j(r, M, i, j, hmr, hj))),
          Equal.sym(B.Q, Mat.mat_at(M, i, col), V.qvec_at(mat_row(M, i), col), mat_at_eq_row_at(M, i, col))))
      B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(c, mat_swap_mat(r, i, j), M), k, col), Mat.mat_at(M, i, col),
        Mat.mat_at(mat_swap_rows(M, i, j), k, col),
        mat_at_mul_basis_row(r, c, mat_swap_mat(r, i, j), M, k, i, col, hm, hcol, hsrow),
        q_eq_of_eq(Mat.mat_at(M, i, col), Mat.mat_at(mat_swap_rows(M, i, j), k, col),
          Equal.sym(B.Q, Mat.mat_at(mat_swap_rows(M, i, j), k, col), Mat.mat_at(M, i, col), hrhs)))
    case B.OrR{+hnkj}:
      +hsrow = Equal.trans(V.QVec(), mat_row(mat_swap_mat(r, i, j), k), mat_row(Mat.mat_id(r), k), Mat.qvec_basis(r, k),
        mat_row_swap_rows_other(Mat.mat_id(r), i, j, k, he => nat_ne_to_not(k, i, hki, he), he => nat_ne_to_not(k, j, hnkj, he)),
        mat_row_id(r, k, hk))
      +hrhs = Equal.trans(B.Q, Mat.mat_at(mat_swap_rows(M, i, j), k, col), V.qvec_at(mat_row(mat_swap_rows(M, i, j), k), col),
        Mat.mat_at(M, k, col),
        mat_at_eq_row_at(mat_swap_rows(M, i, j), k, col),
        Equal.trans(B.Q, V.qvec_at(mat_row(mat_swap_rows(M, i, j), k), col), V.qvec_at(mat_row(M, k), col), Mat.mat_at(M, k, col),
          Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, col), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, k),
            mat_row_swap_rows_other(M, i, j, k, he => nat_ne_to_not(k, i, hki, he), he => nat_ne_to_not(k, j, hnkj, he))),
          Equal.sym(B.Q, Mat.mat_at(M, k, col), V.qvec_at(mat_row(M, k), col), mat_at_eq_row_at(M, k, col))))
      B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(c, mat_swap_mat(r, i, j), M), k, col), Mat.mat_at(M, k, col),
        Mat.mat_at(mat_swap_rows(M, i, j), k, col),
        mat_at_mul_basis_row(r, c, mat_swap_mat(r, i, j), M, k, k, col, hm, hcol, hsrow),
        q_eq_of_eq(Mat.mat_at(M, k, col), Mat.mat_at(mat_swap_rows(M, i, j), k, col),
          Equal.sym(B.Q, Mat.mat_at(mat_swap_rows(M, i, j), k, col), Mat.mat_at(M, k, col), hrhs)))

def swap_mul.step1(+r: Nat, +c: Nat, +M: V.QMat(), +i: Nat, +j: Nat, +k: Nat, +col: Nat,
  +hm: Mat.mat_shape(r, c, M), +hi: N.NatLt(i, r), +hj: N.NatLt(j, r), +hne: NatNe(i, j),
  +hcol: N.NatLt(col, c), +hk: N.NatLt(k, r), d1: B.POr<&2, &2, {k == i : Nat}, NatNe(k, i)>) ->
  B.Q.eq(Mat.mat_at(Mat.mat_mul(c, mat_swap_mat(r, i, j), M), k, col), Mat.mat_at(mat_swap_rows(M, i, j), k, col)):
  match d1:
    case B.OrL{+hki}:
      +hid = mat_shape_rows(r, r, Mat.mat_id(r), Mat.mat_shape_id(r))
      +hmr = mat_shape_rows(r, c, M, hm)
      +hsrow = Equal.trans(V.QVec(), mat_row(mat_swap_mat(r, i, j), k), mat_row(Mat.mat_id(r), j), Mat.qvec_basis(r, j),
        Equal.trans(V.QVec(), mat_row(mat_swap_mat(r, i, j), k), mat_row(mat_swap_mat(r, i, j), i), mat_row(Mat.mat_id(r), j),
          Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_mat(r, i, j), t), k, i, hki),
          mat_row_swap_rows_i(r, Mat.mat_id(r), i, j, hid, hi, he => nat_ne_to_not(i, j, hne, he))),
        mat_row_id(r, j, hj))
      +hrhs = Equal.trans(B.Q, Mat.mat_at(mat_swap_rows(M, i, j), k, col), V.qvec_at(mat_row(mat_swap_rows(M, i, j), k), col),
        Mat.mat_at(M, j, col),
        mat_at_eq_row_at(mat_swap_rows(M, i, j), k, col),
        Equal.trans(B.Q, V.qvec_at(mat_row(mat_swap_rows(M, i, j), k), col), V.qvec_at(mat_row(M, j), col), Mat.mat_at(M, j, col),
          Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, col), mat_row(mat_swap_rows(M, i, j), k), mat_row(M, j),
            Equal.trans(V.QVec(), mat_row(mat_swap_rows(M, i, j), k), mat_row(mat_swap_rows(M, i, j), i), mat_row(M, j),
              Equal.cong(Nat, V.QVec(), t => mat_row(mat_swap_rows(M, i, j), t), k, i, hki),
              mat_row_swap_rows_i(r, M, i, j, hmr, hi, he => nat_ne_to_not(i, j, hne, he)))),
          Equal.sym(B.Q, Mat.mat_at(M, j, col), V.qvec_at(mat_row(M, j), col), mat_at_eq_row_at(M, j, col))))
      B.Q.eq_trans(Mat.mat_at(Mat.mat_mul(c, mat_swap_mat(r, i, j), M), k, col), Mat.mat_at(M, j, col),
        Mat.mat_at(mat_swap_rows(M, i, j), k, col),
        mat_at_mul_basis_row(r, c, mat_swap_mat(r, i, j), M, k, j, col, hm, hcol, hsrow),
        q_eq_of_eq(Mat.mat_at(M, j, col), Mat.mat_at(mat_swap_rows(M, i, j), k, col),
          Equal.sym(B.Q, Mat.mat_at(mat_swap_rows(M, i, j), k, col), Mat.mat_at(M, j, col), hrhs)))
    case B.OrR{+hnki}: swap_mul.step2(r, c, M, i, j, k, col, hm, hi, hj, hcol, hk, hnki, N.nat_trichotomy(k, j))

def swap_mul.entry(+e: SwapMulEnv, +k: Nat, +col: Nat,
  hk: N.NatLt(k, SwapMulEnv.r(e)), hcol: N.NatLt(col, SwapMulEnv.c(e))) ->
  B.Q.eq(Mat.mat_at(SwapMulEnv.lhs(e), k, col), Mat.mat_at(SwapMulEnv.rhs(e), k, col)):
  match e hk hcol:
    case MkSwapMulEnv{r, c, M, i, j, hm, hi, hj, hne} hk0 hcol0:
      swap_mul.step1(r, c, M, i, j, k, col, hm, hi, hj, hne, hcol0, hk0, N.nat_trichotomy(k, i))

def mat_swap_mat_mul(+r: Nat, +c: Nat, +M: V.QMat(), +i: Nat, +j: Nat,
  +hm: Mat.mat_shape(r, c, M), +hi: N.NatLt(i, r), +hj: N.NatLt(j, r), +hne: NatNe(i, j)) ->
  Mat.mat_eq(Mat.mat_mul(c, mat_swap_mat(r, i, j), M), mat_swap_rows(M, i, j)):
  mat_eq_of_at_lt(~SwapMulEnv, ~SwapMulEnv.r, ~SwapMulEnv.c, ~SwapMulEnv.lhs, ~SwapMulEnv.rhs,
    ~swap_mul.entry, MkSwapMulEnv{r, c, M, i, j, hm, hi, hj, hne},
    Mat.mat_shape_mul(r, r, c, mat_swap_mat(r, i, j), M, mat_shape_swap_mat(r, i, j, hi, hj), hm),
    mat_shape_swap_rows(r, c, M, i, j, hm, hi, hj))

# Symmetry of swap matrix: `S^T == S`.
type SwapMatSymEnv is Data:
  MkSwapMatSymEnv{n: Nat, i: Nat, j: Nat, hi: N.NatLt(i, n), hj: N.NatLt(j, n), hne: NatNe(i, j)}

def SwapMatSymEnv.n(+e: SwapMatSymEnv) -> Nat:
  match e:
    case MkSwapMatSymEnv{n, _, _, _, _, _}: n

def SwapMatSymEnv.lhs(+e: SwapMatSymEnv) -> V.QMat():
  match e:
    case MkSwapMatSymEnv{n, i, j, _, _, _}: Mat.mat_transpose(n, mat_swap_mat(n, i, j))

def SwapMatSymEnv.rhs(+e: SwapMatSymEnv) -> V.QMat():
  match e:
    case MkSwapMatSymEnv{n, i, j, _, _, _}: mat_swap_mat(n, i, j)

def mat_at_swap_mat_i(+n: Nat, +i: Nat, +j: Nat, +b: Nat, +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), +hne: NatNe(i, j)) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), i, b) == V.qvec_at(Mat.qvec_basis(n, j), b) : B.Q}:
  +hid = mat_shape_rows(n, n, Mat.mat_id(n), Mat.mat_shape_id(n))
  Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), i, b), V.qvec_at(mat_row(mat_swap_mat(n, i, j), i), b),
    V.qvec_at(Mat.qvec_basis(n, j), b),
    mat_at_eq_row_at(mat_swap_mat(n, i, j), i, b),
    Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, b), mat_row(mat_swap_mat(n, i, j), i), Mat.qvec_basis(n, j),
      Equal.trans(V.QVec(), mat_row(mat_swap_mat(n, i, j), i), mat_row(Mat.mat_id(n), j), Mat.qvec_basis(n, j),
        mat_row_swap_rows_i(n, Mat.mat_id(n), i, j, hid, hi, he => nat_ne_to_not(i, j, hne, he)),
        mat_row_id(n, j, hj))))

def mat_at_swap_mat_j(+n: Nat, +i: Nat, +j: Nat, +b: Nat, +hi: N.NatLt(i, n), +hj: N.NatLt(j, n)) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), j, b) == V.qvec_at(Mat.qvec_basis(n, i), b) : B.Q}:
  +hid = mat_shape_rows(n, n, Mat.mat_id(n), Mat.mat_shape_id(n))
  Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), j, b), V.qvec_at(mat_row(mat_swap_mat(n, i, j), j), b),
    V.qvec_at(Mat.qvec_basis(n, i), b),
    mat_at_eq_row_at(mat_swap_mat(n, i, j), j, b),
    Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, b), mat_row(mat_swap_mat(n, i, j), j), Mat.qvec_basis(n, i),
      Equal.trans(V.QVec(), mat_row(mat_swap_mat(n, i, j), j), mat_row(Mat.mat_id(n), i), Mat.qvec_basis(n, i),
        mat_row_swap_rows_j(n, Mat.mat_id(n), i, j, hid, hj), mat_row_id(n, i, hi))))

def mat_at_swap_mat_other(+n: Nat, +i: Nat, +j: Nat, +a: Nat, +b: Nat,
  +ha: N.NatLt(a, n), +hai: NatNe(a, i), +haj: NatNe(a, j)) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), a, b) == V.qvec_at(Mat.qvec_basis(n, a), b) : B.Q}:
  Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), a, b), V.qvec_at(mat_row(mat_swap_mat(n, i, j), a), b),
    V.qvec_at(Mat.qvec_basis(n, a), b),
    mat_at_eq_row_at(mat_swap_mat(n, i, j), a, b),
    Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, b), mat_row(mat_swap_mat(n, i, j), a), Mat.qvec_basis(n, a),
      Equal.trans(V.QVec(), mat_row(mat_swap_mat(n, i, j), a), mat_row(Mat.mat_id(n), a), Mat.qvec_basis(n, a),
        mat_row_swap_rows_other(Mat.mat_id(n), i, j, a, he => nat_ne_to_not(a, i, hai, he), he => nat_ne_to_not(a, j, haj, he)),
        mat_row_id(n, a, ha))))

def swap_mat_at_sym.b2(+n: Nat, +i: Nat, +j: Nat, +a: Nat, +b: Nat,
  +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), +hne: NatNe(i, j), +ha: N.NatLt(a, n), +hb: N.NatLt(b, n),
  +hai: NatNe(a, i), +haj: NatNe(a, j), +hbi: NatNe(b, i),
  db2: B.POr<&2, &2, {b == j : Nat}, NatNe(b, j)>) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), b, a) == Mat.mat_at(mat_swap_mat(n, i, j), a, b) : B.Q}:
  match db2:
    case B.OrL{+hbj}:
      # a != i, a != j, b == j -> LHS = basis(n, i)[a] = 0, RHS = basis(n, a)[j] = 0
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, a), B.Q.zero(), Mat.mat_at(mat_swap_mat(n, i, j), a, b),
        Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, a), V.qvec_at(Mat.qvec_basis(n, i), a), B.Q.zero(),
          Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, a), Mat.mat_at(mat_swap_mat(n, i, j), j, a), V.qvec_at(Mat.qvec_basis(n, i), a),
            Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), t, a), b, j, hbj),
            mat_at_swap_mat_j(n, i, j, a, hi, hj)),
          qvec_at_basis_ne(n, i, a, he => nat_ne_to_not(a, i, hai, Equal.sym(Nat, i, a, he)))),
        Equal.sym(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), a, b), B.Q.zero(),
          Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), a, b), V.qvec_at(Mat.qvec_basis(n, a), b), B.Q.zero(),
            mat_at_swap_mat_other(n, i, j, a, b, ha, hai, haj),
            qvec_at_basis_ne(n, a, b, he => nat_ne_to_not(a, j, haj, Equal.trans(Nat, a, b, j, he, hbj))))))
    case B.OrR{+hnbj}:
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, a), V.qvec_at(Mat.qvec_basis(n, b), a), Mat.mat_at(mat_swap_mat(n, i, j), a, b),
        mat_at_swap_mat_other(n, i, j, b, a, hb, hbi, hnbj),
        Equal.trans(B.Q, V.qvec_at(Mat.qvec_basis(n, b), a), V.qvec_at(Mat.qvec_basis(n, a), b), Mat.mat_at(mat_swap_mat(n, i, j), a, b),
          qvec_at_basis_sym(n, b, a),
          Equal.sym(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), a, b), V.qvec_at(Mat.qvec_basis(n, a), b),
            mat_at_swap_mat_other(n, i, j, a, b, ha, hai, haj))))

def swap_mat_at_sym.b1(+n: Nat, +i: Nat, +j: Nat, +a: Nat, +b: Nat,
  +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), +hne: NatNe(i, j), +ha: N.NatLt(a, n), +hb: N.NatLt(b, n),
  +hai: NatNe(a, i), +haj: NatNe(a, j),
  db1: B.POr<&2, &2, {b == i : Nat}, NatNe(b, i)>) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), b, a) == Mat.mat_at(mat_swap_mat(n, i, j), a, b) : B.Q}:
  match db1:
    case B.OrL{+hbi}:
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, a), B.Q.zero(), Mat.mat_at(mat_swap_mat(n, i, j), a, b),
        Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, a), V.qvec_at(Mat.qvec_basis(n, j), a), B.Q.zero(),
          Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, a), Mat.mat_at(mat_swap_mat(n, i, j), i, a), V.qvec_at(Mat.qvec_basis(n, j), a),
            Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), t, a), b, i, hbi),
            mat_at_swap_mat_i(n, i, j, a, hi, hj, hne)),
          qvec_at_basis_ne(n, j, a, he => nat_ne_to_not(a, j, haj, Equal.sym(Nat, j, a, he)))),
        Equal.sym(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), a, b), B.Q.zero(),
          Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), a, b), V.qvec_at(Mat.qvec_basis(n, a), b), B.Q.zero(),
            mat_at_swap_mat_other(n, i, j, a, b, ha, hai, haj),
            qvec_at_basis_ne(n, a, b, he => nat_ne_to_not(a, i, hai, Equal.trans(Nat, a, b, i, he, hbi))))))
    case B.OrR{+hnbi}: swap_mat_at_sym.b2(n, i, j, a, b, hi, hj, hne, ha, hb, hai, haj, hnbi, N.nat_trichotomy(b, j))

def swap_mat_at_sym.bj2(+n: Nat, +i: Nat, +j: Nat, +b: Nat,
  +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), +hne: NatNe(i, j), +hb: N.NatLt(b, n), +hbi: NatNe(b, i),
  db2: B.POr<&2, &2, {b == j : Nat}, NatNe(b, j)>) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), b, j) == Mat.mat_at(mat_swap_mat(n, i, j), j, b) : B.Q}:
  match db2:
    case B.OrL{+hbj}:
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, j), Mat.mat_at(mat_swap_mat(n, i, j), j, j), Mat.mat_at(mat_swap_mat(n, i, j), j, b),
        Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), t, j), b, j, hbj),
        Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), j, t), j, b, Equal.sym(Nat, b, j, hbj)))
    case B.OrR{+hnbj}:
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, j), B.Q.zero(), Mat.mat_at(mat_swap_mat(n, i, j), j, b),
        Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, j), V.qvec_at(Mat.qvec_basis(n, b), j), B.Q.zero(),
          mat_at_swap_mat_other(n, i, j, b, j, hb, hbi, hnbj),
          qvec_at_basis_ne(n, b, j, he => nat_ne_to_not(b, j, hnbj, he))),
        Equal.sym(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), j, b), B.Q.zero(),
          Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), j, b), V.qvec_at(Mat.qvec_basis(n, i), b), B.Q.zero(),
            mat_at_swap_mat_j(n, i, j, b, hi, hj),
            qvec_at_basis_ne(n, i, b, he => nat_ne_to_not(b, i, hbi, Equal.sym(Nat, i, b, he))))))

def swap_mat_at_sym.bj1(+n: Nat, +i: Nat, +j: Nat, +b: Nat,
  +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), +hne: NatNe(i, j), +hb: N.NatLt(b, n),
  db1: B.POr<&2, &2, {b == i : Nat}, NatNe(b, i)>) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), b, j) == Mat.mat_at(mat_swap_mat(n, i, j), j, b) : B.Q}:
  match db1:
    case B.OrL{+hbi}:
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, j), B.Q.one(), Mat.mat_at(mat_swap_mat(n, i, j), j, b),
        Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, j), V.qvec_at(Mat.qvec_basis(n, j), j), B.Q.one(),
          Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, j), Mat.mat_at(mat_swap_mat(n, i, j), i, j), V.qvec_at(Mat.qvec_basis(n, j), j),
            Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), t, j), b, i, hbi),
            mat_at_swap_mat_i(n, i, j, j, hi, hj, hne)),
          qvec_at_basis_diag(n, j, hj)),
        Equal.sym(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), j, b), B.Q.one(),
          Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), j, b), V.qvec_at(Mat.qvec_basis(n, i), i), B.Q.one(),
            Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), j, b), Mat.mat_at(mat_swap_mat(n, i, j), j, i), V.qvec_at(Mat.qvec_basis(n, i), i),
              Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), j, t), b, i, hbi),
              mat_at_swap_mat_j(n, i, j, i, hi, hj)),
            qvec_at_basis_diag(n, i, hi))))
    case B.OrR{+hnbi}: swap_mat_at_sym.bj2(n, i, j, b, hi, hj, hne, hb, hnbi, N.nat_trichotomy(b, j))

def swap_mat_at_sym.bi2(+n: Nat, +i: Nat, +j: Nat, +b: Nat,
  +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), +hne: NatNe(i, j), +hb: N.NatLt(b, n), +hbi: NatNe(b, i),
  db2: B.POr<&2, &2, {b == j : Nat}, NatNe(b, j)>) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), b, i) == Mat.mat_at(mat_swap_mat(n, i, j), i, b) : B.Q}:
  match db2:
    case B.OrL{+hbj}:
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, i), B.Q.one(), Mat.mat_at(mat_swap_mat(n, i, j), i, b),
        Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, i), V.qvec_at(Mat.qvec_basis(n, i), i), B.Q.one(),
          Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, i), Mat.mat_at(mat_swap_mat(n, i, j), j, i), V.qvec_at(Mat.qvec_basis(n, i), i),
            Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), t, i), b, j, hbj),
            mat_at_swap_mat_j(n, i, j, i, hi, hj)),
          qvec_at_basis_diag(n, i, hi)),
        Equal.sym(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), i, b), B.Q.one(),
          Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), i, b), V.qvec_at(Mat.qvec_basis(n, j), j), B.Q.one(),
            Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), i, b), Mat.mat_at(mat_swap_mat(n, i, j), i, j), V.qvec_at(Mat.qvec_basis(n, j), j),
              Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), i, t), b, j, hbj),
              mat_at_swap_mat_i(n, i, j, j, hi, hj, hne)),
            qvec_at_basis_diag(n, j, hj))))
    case B.OrR{+hnbj}:
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, i), B.Q.zero(), Mat.mat_at(mat_swap_mat(n, i, j), i, b),
        Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, i), V.qvec_at(Mat.qvec_basis(n, b), i), B.Q.zero(),
          mat_at_swap_mat_other(n, i, j, b, i, hb, hbi, hnbj),
          qvec_at_basis_ne(n, b, i, he => nat_ne_to_not(b, i, hbi, he))),
        Equal.sym(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), i, b), B.Q.zero(),
          Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), i, b), V.qvec_at(Mat.qvec_basis(n, j), b), B.Q.zero(),
            mat_at_swap_mat_i(n, i, j, b, hi, hj, hne),
            qvec_at_basis_ne(n, j, b, he => nat_ne_to_not(b, j, hnbj, Equal.sym(Nat, j, b, he))))))

def swap_mat_at_sym.bi1(+n: Nat, +i: Nat, +j: Nat, +b: Nat,
  +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), +hne: NatNe(i, j), +hb: N.NatLt(b, n),
  db1: B.POr<&2, &2, {b == i : Nat}, NatNe(b, i)>) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), b, i) == Mat.mat_at(mat_swap_mat(n, i, j), i, b) : B.Q}:
  match db1:
    case B.OrL{+hbi}:
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, i), Mat.mat_at(mat_swap_mat(n, i, j), i, i), Mat.mat_at(mat_swap_mat(n, i, j), i, b),
        Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), t, i), b, i, hbi),
        Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), i, t), i, b, Equal.sym(Nat, b, i, hbi)))
    case B.OrR{+hnbi}: swap_mat_at_sym.bi2(n, i, j, b, hi, hj, hne, hb, hnbi, N.nat_trichotomy(b, j))

def swap_mat_at_sym.a2(+n: Nat, +i: Nat, +j: Nat, +a: Nat, +b: Nat,
  +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), +hne: NatNe(i, j), +ha: N.NatLt(a, n), +hb: N.NatLt(b, n),
  +hai: NatNe(a, i), da2: B.POr<&2, &2, {a == j : Nat}, NatNe(a, j)>) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), b, a) == Mat.mat_at(mat_swap_mat(n, i, j), a, b) : B.Q}:
  match da2:
    case B.OrL{+haj}:
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, a), Mat.mat_at(mat_swap_mat(n, i, j), b, j), Mat.mat_at(mat_swap_mat(n, i, j), a, b),
        Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), b, t), a, j, haj),
        Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, j), Mat.mat_at(mat_swap_mat(n, i, j), j, b), Mat.mat_at(mat_swap_mat(n, i, j), a, b),
          swap_mat_at_sym.bj1(n, i, j, b, hi, hj, hne, hb, N.nat_trichotomy(b, i)),
          Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), t, b), j, a, Equal.sym(Nat, a, j, haj))))
    case B.OrR{+hnaj}: swap_mat_at_sym.b1(n, i, j, a, b, hi, hj, hne, ha, hb, hai, hnaj, N.nat_trichotomy(b, i))

def swap_mat_at_sym.a1(+n: Nat, +i: Nat, +j: Nat, +a: Nat, +b: Nat,
  +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), +hne: NatNe(i, j), +ha: N.NatLt(a, n), +hb: N.NatLt(b, n),
  da1: B.POr<&2, &2, {a == i : Nat}, NatNe(a, i)>) ->
  {Mat.mat_at(mat_swap_mat(n, i, j), b, a) == Mat.mat_at(mat_swap_mat(n, i, j), a, b) : B.Q}:
  match da1:
    case B.OrL{+hai}:
      Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, a), Mat.mat_at(mat_swap_mat(n, i, j), b, i), Mat.mat_at(mat_swap_mat(n, i, j), a, b),
        Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), b, t), a, i, hai),
        Equal.trans(B.Q, Mat.mat_at(mat_swap_mat(n, i, j), b, i), Mat.mat_at(mat_swap_mat(n, i, j), i, b), Mat.mat_at(mat_swap_mat(n, i, j), a, b),
          swap_mat_at_sym.bi1(n, i, j, b, hi, hj, hne, hb, N.nat_trichotomy(b, i)),
          Equal.cong(Nat, B.Q, t => Mat.mat_at(mat_swap_mat(n, i, j), t, b), i, a, Equal.sym(Nat, a, i, hai))))
    case B.OrR{+hnai}: swap_mat_at_sym.a2(n, i, j, a, b, hi, hj, hne, ha, hb, hnai, N.nat_trichotomy(a, j))

def swap_mat_sym.entry(+e: SwapMatSymEnv, +a: Nat, +b: Nat,
  ha: N.NatLt(a, SwapMatSymEnv.n(e)), hb: N.NatLt(b, SwapMatSymEnv.n(e))) ->
  B.Q.eq(Mat.mat_at(SwapMatSymEnv.lhs(e), a, b), Mat.mat_at(SwapMatSymEnv.rhs(e), a, b)):
  match e ha hb:
    case MkSwapMatSymEnv{n, i, j, hi, hj, hne} ha0 hb0:
      +hs = mat_shape_swap_mat(n, i, j, hi, hj)
      q_eq_of_eq(Mat.mat_at(Mat.mat_transpose(n, mat_swap_mat(n, i, j)), a, b), Mat.mat_at(mat_swap_mat(n, i, j), a, b),
        Equal.trans(B.Q, Mat.mat_at(Mat.mat_transpose(n, mat_swap_mat(n, i, j)), a, b),
          Mat.mat_at(mat_swap_mat(n, i, j), b, a), Mat.mat_at(mat_swap_mat(n, i, j), a, b),
          Mat.mat_at_transpose(n, mat_swap_mat(n, i, j), mat_shape_all_len(n, n, mat_swap_mat(n, i, j), hs), a, b),
          swap_mat_at_sym.a1(n, i, j, a, b, hi, hj, hne, ha0, hb0, N.nat_trichotomy(a, i))))

def mat_transpose_swap_mat(+n: Nat, +i: Nat, +j: Nat, +hi: N.NatLt(i, n), +hj: N.NatLt(j, n), +hne: NatNe(i, j)) ->
  Mat.mat_eq(Mat.mat_transpose(n, mat_swap_mat(n, i, j)), mat_swap_mat(n, i, j)):
  +hs = mat_shape_swap_mat(n, i, j, hi, hj)
  mat_eq_of_at_lt(~SwapMatSymEnv, ~SwapMatSymEnv.n, ~SwapMatSymEnv.n, ~SwapMatSymEnv.lhs, ~SwapMatSymEnv.rhs,
    ~swap_mat_sym.entry, MkSwapMatSymEnv{n, i, j, hi, hj, hne},
    Mat.mat_shape_transpose(n, n, mat_swap_mat(n, i, j), hs), hs)


# ============================================================================
# Section 3f: Multiplicativity (det(A * B) = det(A) * det(B)) and Transpose
#             Invariance (det(A^T) = det(A))
# ============================================================================

def all_zero_of_at_from(~E: Data, ~c_of: @+e: E -> Nat, ~v_of: @+e: E -> V.QVec(),
  ~hall: @+e: E -> @+j: Nat -> N.NatLt(j, c_of(e)) -> B.Q.eq(V.qvec_at(v_of(e), j), B.Q.zero()),
  +e: E, +rem: Nat, +k: Nat, +v: V.QVec(),
  +ev: {v == qvec_drop(k, v_of(e)) : V.QVec()},
  +hk: N.NatLe(Nat.add(k, rem), c_of(e)), hv: {V.qvec_len(v) == rem : Nat}) -> V.AllZero(v):
  match rem v hv:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, xs} h0: B.Empty.elim(V.AllZero(v), N.nat_succ_ne_zero(V.qvec_len(xs), h0))
    case 1n+r1 Nil{} h0: B.Empty.elim(V.AllZero(Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+x, +xs} hv1:
      +hx = q_eq_of_eq(x, V.qvec_at(v_of(e), k), qvec_eq_of_at.head(v_of(e), k, x, xs, ev))
      B.AndIntro{
        B.Q.eq_trans(x, V.qvec_at(v_of(e), k), B.Q.zero(), hx,
          hall(e, k, nat_lt_of_add_succ_le(k, r1, c_of(e), hk))),
        all_zero_of_at_from(~E, ~c_of, ~v_of, ~hall, e, r1, 1n+k, xs,
          qvec_eq_of_at.tail(v_of(e), k, x, xs, ev),
          nat_le_shift_succ(k, r1, c_of(e), hk),
          N.nat_succ_inj(V.qvec_len(xs), r1, hv1))}

def all_zero_of_at_lt(~E: Data, ~c_of: @+e: E -> Nat, ~v_of: @+e: E -> V.QVec(),
  ~hall: @+e: E -> @+j: Nat -> N.NatLt(j, c_of(e)) -> B.Q.eq(V.qvec_at(v_of(e), j), B.Q.zero()),
  +e: E, hv: {V.qvec_len(v_of(e)) == c_of(e) : Nat}) -> V.AllZero(v_of(e)):
  all_zero_of_at_from(~E, ~c_of, ~v_of, ~hall, e, c_of(e), 0n, v_of(e), {==}, N.nat_le_refl(c_of(e)), hv)

# --- Dropping a column from a matrix product: `drop_col(A * B, j) == A * drop_col(B, j)` ---

def qvec_drop_at_mul_row(+row: V.QVec(), +Bt: V.QMat(), +j: Nat) ->
  {qvec_drop_at(Mat.mat_mul_row(row, Bt), j) == Mat.mat_mul_row(row, mat_drop_row(Bt, j)) : V.QVec()}:
  match Bt j:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{+col, +rest} 1n+j1:
      Equal.cong(V.QVec(), V.QVec(), t => Con{V.qdot(row, col), t},
        qvec_drop_at(Mat.mat_mul_row(row, rest), j1),
        Mat.mat_mul_row(row, mat_drop_row(rest, j1)),
        qvec_drop_at_mul_row(row, rest, j1))

def mat_drop_col_mul_t(+A: V.QMat(), +Bt: V.QMat(), +j: Nat) ->
  {mat_drop_col(Mat.mat_mul_t(A, Bt), j) == Mat.mat_mul_t(A, mat_drop_row(Bt, j)) : V.QMat()}:
  match A:
    case Nil{}: {==}
    case Con{+r, +rest}:
      Equal.trans(V.QMat(),
        Con{qvec_drop_at(Mat.mat_mul_row(r, Bt), j), mat_drop_col(Mat.mat_mul_t(rest, Bt), j)},
        Con{Mat.mat_mul_row(r, mat_drop_row(Bt, j)), mat_drop_col(Mat.mat_mul_t(rest, Bt), j)},
        Con{Mat.mat_mul_row(r, mat_drop_row(Bt, j)), Mat.mat_mul_t(rest, mat_drop_row(Bt, j))},
        Equal.cong(V.QVec(), V.QMat(), t => Con{t, mat_drop_col(Mat.mat_mul_t(rest, Bt), j)},
          qvec_drop_at(Mat.mat_mul_row(r, Bt), j), Mat.mat_mul_row(r, mat_drop_row(Bt, j)),
          qvec_drop_at_mul_row(r, Bt, j)),
        Equal.cong(V.QMat(), V.QMat(), t => Con{Mat.mat_mul_row(r, mat_drop_row(Bt, j)), t},
          mat_drop_col(Mat.mat_mul_t(rest, Bt), j), Mat.mat_mul_t(rest, mat_drop_row(Bt, j)),
          mat_drop_col_mul_t(rest, Bt, j)))

type DropRowTransEnv is Data:
  MkDropRowTransEnv{k: Nat, m: Nat, B: V.QMat(), j: Nat, hb: Mat.mat_shape(k, 1n+m, B), hj: N.NatLt(j, 1n+m)}

def DropRowTransEnv.r(+e: DropRowTransEnv) -> Nat:
  match e:
    case MkDropRowTransEnv{_, m, _, _, _, _}: m

def DropRowTransEnv.c(+e: DropRowTransEnv) -> Nat:
  match e:
    case MkDropRowTransEnv{k, _, _, _, _, _}: k

def DropRowTransEnv.lhs(+e: DropRowTransEnv) -> V.QMat():
  match e:
    case MkDropRowTransEnv{_, m, B, j, _, _}: mat_drop_row(Mat.mat_transpose(1n+m, B), j)

def DropRowTransEnv.rhs(+e: DropRowTransEnv) -> V.QMat():
  match e:
    case MkDropRowTransEnv{_, m, B, j, _, _}: Mat.mat_transpose(m, mat_drop_col(B, j))

def drop_row_trans.entry(+e: DropRowTransEnv, +a: Nat, +b: Nat,
  ha: N.NatLt(a, DropRowTransEnv.r(e)), hb0: N.NatLt(b, DropRowTransEnv.c(e))) ->
  B.Q.eq(Mat.mat_at(DropRowTransEnv.lhs(e), a, b), Mat.mat_at(DropRowTransEnv.rhs(e), a, b)):
  match e:
    case MkDropRowTransEnv{k, m, B, j, hb, hj}:
      +hB_all = mat_shape_all_len(k, 1n+m, B, hb)
      +hdrop_all = mat_shape_all_len(k, m, mat_drop_col(B, j), mat_shape_drop_col(k, m, B, j, hb, hj))
      q_eq_of_eq(Mat.mat_at(mat_drop_row(Mat.mat_transpose(1n+m, B), j), a, b),
        Mat.mat_at(Mat.mat_transpose(m, mat_drop_col(B, j)), a, b),
        Equal.trans(B.Q,
          Mat.mat_at(mat_drop_row(Mat.mat_transpose(1n+m, B), j), a, b),
          Mat.mat_at(B, b, skip_idx(j, a)),
          Mat.mat_at(Mat.mat_transpose(m, mat_drop_col(B, j)), a, b),
          Equal.trans(B.Q,
            Mat.mat_at(mat_drop_row(Mat.mat_transpose(1n+m, B), j), a, b),
            Mat.mat_at(Mat.mat_transpose(1n+m, B), skip_idx(j, a), b),
            Mat.mat_at(B, b, skip_idx(j, a)),
            mat_at_drop_row(Mat.mat_transpose(1n+m, B), j, a, b),
            Mat.mat_at_transpose(1n+m, B, hB_all, skip_idx(j, a), b)),
          Equal.sym(B.Q,
            Mat.mat_at(Mat.mat_transpose(m, mat_drop_col(B, j)), a, b),
            Mat.mat_at(B, b, skip_idx(j, a)),
            Equal.trans(B.Q,
              Mat.mat_at(Mat.mat_transpose(m, mat_drop_col(B, j)), a, b),
              Mat.mat_at(mat_drop_col(B, j), b, a),
              Mat.mat_at(B, b, skip_idx(j, a)),
              Mat.mat_at_transpose(m, mat_drop_col(B, j), hdrop_all, a, b),
              mat_at_drop_col(B, j, b, a)))))

def mat_drop_row_transpose(+k: Nat, +m: Nat, +B: V.QMat(), +j: Nat,
  +hb: Mat.mat_shape(k, 1n+m, B), +hj: N.NatLt(j, 1n+m)) ->
  Mat.mat_eq(mat_drop_row(Mat.mat_transpose(1n+m, B), j), Mat.mat_transpose(m, mat_drop_col(B, j))):
  mat_eq_of_at_lt(~DropRowTransEnv, ~DropRowTransEnv.r, ~DropRowTransEnv.c,
    ~DropRowTransEnv.lhs, ~DropRowTransEnv.rhs, ~drop_row_trans.entry,
    MkDropRowTransEnv{k, m, B, j, hb, hj},
    mat_shape_drop_row(m, k, Mat.mat_transpose(1n+m, B), j, Mat.mat_shape_transpose(k, 1n+m, B, hb), hj),
    Mat.mat_shape_transpose(k, m, mat_drop_col(B, j), mat_shape_drop_col(k, m, B, j, hb, hj)))

def mat_drop_col_mul(+r: Nat, +k: Nat, +m: Nat, +A: V.QMat(), +B: V.QMat(), +j: Nat,
  +hb: Mat.mat_shape(k, 1n+m, B), +hj: N.NatLt(j, 1n+m)) ->
  Mat.mat_eq(mat_drop_col(Mat.mat_mul(1n+m, A, B), j), Mat.mat_mul(m, A, mat_drop_col(B, j))):
  Mat.mat_eq_trans(
    mat_drop_col(Mat.mat_mul(1n+m, A, B), j),
    Mat.mat_mul_t(A, mat_drop_row(Mat.mat_transpose(1n+m, B), j)),
    Mat.mat_mul(m, A, mat_drop_col(B, j)),
    Mat.mat_eq_of_eq(mat_drop_col(Mat.mat_mul(1n+m, A, B), j),
      Mat.mat_mul_t(A, mat_drop_row(Mat.mat_transpose(1n+m, B), j)),
      mat_drop_col_mul_t(A, Mat.mat_transpose(1n+m, B), j)),
    mat_mul_t_congr(A, A, mat_drop_row(Mat.mat_transpose(1n+m, B), j),
      Mat.mat_transpose(m, mat_drop_col(B, j)), Mat.mat_eq_refl(A),
      mat_drop_row_transpose(k, m, B, j, hb, hj)))

# --- Row-times-matrix equals linear combination of rows ---

def qvec_cons_head_tail(+k1: Nat, +v: V.QVec(), hv: {V.qvec_len(v) == 1n+k1 : Nat}) ->
  {v == Con{V.qvec_head(v), V.qvec_tail(v)} : V.QVec()}:
  match v hv:
    case Nil{} h0: B.Empty.elim({Nil{} == Con{B.Q.zero(), Nil{}} : V.QVec()}, N.nat_zero_ne_succ(k1, h0))
    case Con{_, _} _: {==}

def mat_row_drop_col0(+M: V.QMat(), +j: Nat) ->
  {mat_row(V.mat_drop_col0(M), j) == V.qvec_tail(mat_row(M, j)) : V.QVec()}:
  match M j:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{_, rest} 1n+j1: mat_row_drop_col0(rest, j1)

def qvec_head_eq_at0(+v: V.QVec()) -> {V.qvec_head(v) == V.qvec_at(v, 0n) : B.Q}:
  match v:
    case Nil{}: {==}
    case Con{_, _}: {==}

def qdot_eq_at_lincomb(+k: Nat, +cols: Nat, +u: V.QVec(), +B: V.QMat(), +j: Nat,
  hu: {V.qvec_len(u) == k : Nat}, hb: Mat.mat_shape(k, cols, B), +hj: N.NatLt(j, cols)) ->
  B.Q.eq(V.qdot(u, mat_row(Mat.mat_transpose(cols, B), j)), V.qvec_at(V.qvec_lincomb(cols, u, B), j)):
  match k u B hu hb:
    case 0n Nil{} Nil{} _ _:
      q_eq_of_eq(B.Q.zero(), V.qvec_at(V.qvec_zero(cols), j),
        Equal.sym(B.Q, V.qvec_at(V.qvec_zero(cols), j), B.Q.zero(), qvec_at_zero(cols, j)))
    case 0n Con{_, ur} _ h0 _:
      B.Empty.elim(B.Q.eq(V.qdot(u, mat_row(Mat.mat_transpose(cols, B), j)), V.qvec_at(V.qvec_lincomb(cols, u, B), j)),
        N.nat_succ_ne_zero(V.qvec_len(ur), h0))
    case 0n _ Con{_, Br} _ B.AndIntro{h0, _}:
      B.Empty.elim(B.Q.eq(V.qdot(u, mat_row(Mat.mat_transpose(cols, B), j)), V.qvec_at(V.qvec_lincomb(cols, u, B), j)),
        N.nat_succ_ne_zero(mat_rows(Br), h0))
    case 1n+k1 Nil{} _ h0 _:
      B.Empty.elim(B.Q.eq(B.Q.zero(), V.qvec_at(V.qvec_zero(cols), j)), N.nat_zero_ne_succ(k1, h0))
    case 1n+k1 _ Nil{} _ B.AndIntro{h0, _}:
      B.Empty.elim(B.Q.eq(V.qdot(u, mat_row(Mat.mat_transpose(cols, Nil{}), j)), V.qvec_at(V.qvec_lincomb(cols, u, Nil{}), j)),
        N.nat_zero_ne_succ(k1, h0))
    case 1n+k1 Con{+c, +ur} Con{+b, +Br} hu1 B.AndIntro{+hr1, B.AndIntro{+hb_len, +hBr_all}}:
      +hB_shape = {B.AndIntro{hr1, B.AndIntro{hb_len, hBr_all}} : Mat.mat_shape(1n+k1, cols, Con{b, Br})}
      +hBr_shape = {B.AndIntro{N.nat_succ_inj(mat_rows(Br), k1, hr1), hBr_all} : Mat.mat_shape(k1, cols, Br)}
      +Bt = Mat.mat_transpose(cols, Con{b, Br})
      +hBt = Mat.mat_shape_transpose(1n+k1, cols, Con{b, Br}, hB_shape)
      +colj = mat_row(Bt, j)
      +hcolj_len = mat_row_len(cols, 1n+k1, Bt, hBt, j, hj)
      +hcolj_hd = Equal.trans(B.Q, V.qvec_head(colj), Mat.mat_at(Bt, j, 0n), V.qvec_at(b, j),
        Equal.trans(B.Q, V.qvec_head(colj), V.qvec_at(colj, 0n), Mat.mat_at(Bt, j, 0n),
          qvec_head_eq_at0(colj),
          Equal.sym(B.Q, Mat.mat_at(Bt, j, 0n), V.qvec_at(colj, 0n), mat_at_eq_row_at(Bt, j, 0n))),
        Mat.mat_at_transpose(cols, Con{b, Br}, B.AndIntro{hb_len, hBr_all}, j, 0n))
      +hcolj_tl = Equal.trans(V.QVec(), V.qvec_tail(colj), mat_row(V.mat_drop_col0(Bt), j),
        mat_row(Mat.mat_transpose(cols, Br), j),
        Equal.sym(V.QVec(), mat_row(V.mat_drop_col0(Bt), j), V.qvec_tail(colj), mat_row_drop_col0(Bt, j)),
        Equal.cong(V.QMat(), V.QVec(), t => mat_row(t, j), V.mat_drop_col0(Bt), Mat.mat_transpose(cols, Br),
          Mat.mat_drop_col0_transpose_cons(cols, b, Br)))
      +hcolj_eq = Equal.trans(V.QVec(), colj, Con{V.qvec_head(colj), V.qvec_tail(colj)},
        Con{V.qvec_at(b, j), mat_row(Mat.mat_transpose(cols, Br), j)},
        qvec_cons_head_tail(k1, colj, hcolj_len),
        Equal.trans(V.QVec(), Con{V.qvec_head(colj), V.qvec_tail(colj)},
          Con{V.qvec_at(b, j), V.qvec_tail(colj)},
          Con{V.qvec_at(b, j), mat_row(Mat.mat_transpose(cols, Br), j)},
          Equal.cong(B.Q, V.QVec(), t => Con{t, V.qvec_tail(colj)}, V.qvec_head(colj), V.qvec_at(b, j), hcolj_hd),
          Equal.cong(V.QVec(), V.QVec(), t => Con{V.qvec_at(b, j), t}, V.qvec_tail(colj),
            mat_row(Mat.mat_transpose(cols, Br), j), hcolj_tl)))
      +h1 = q_eq_of_eq(V.qdot(Con{c, ur}, colj),
        B.Q.add(B.Q.mul(c, V.qvec_at(b, j)), V.qdot(ur, mat_row(Mat.mat_transpose(cols, Br), j))),
        Equal.cong(V.QVec(), B.Q, t => V.qdot(Con{c, ur}, t), colj,
          Con{V.qvec_at(b, j), mat_row(Mat.mat_transpose(cols, Br), j)}, hcolj_eq))
      +hcb_len = Equal.trans(Nat, V.qvec_len(V.qvec_scale(c, b)), V.qvec_len(b), cols, V.qvec_scale_len(c, b), hb_len)
      +hlc_len = V.qvec_lincomb_len(cols, ur, Br, hBr_all)
      +hlen_eq = Equal.trans(Nat, V.qvec_len(V.qvec_scale(c, b)), cols, V.qvec_len(V.qvec_lincomb(cols, ur, Br)),
        hcb_len, Equal.sym(Nat, V.qvec_len(V.qvec_lincomb(cols, ur, Br)), cols, hlc_len))
      +h2 = B.Q.add_congr(
        B.Q.mul(c, V.qvec_at(b, j)), V.qvec_at(V.qvec_scale(c, b), j),
        V.qdot(ur, mat_row(Mat.mat_transpose(cols, Br), j)), V.qvec_at(V.qvec_lincomb(cols, ur, Br), j),
        B.Q.eq_sym(V.qvec_at(V.qvec_scale(c, b), j), B.Q.mul(c, V.qvec_at(b, j)), qvec_at_scale(c, b, j)),
        qdot_eq_at_lincomb(k1, cols, ur, Br, j, N.nat_succ_inj(V.qvec_len(ur), k1, hu1), hBr_shape, hj))
      B.Q.eq_trans(V.qdot(Con{c, ur}, colj),
        B.Q.add(V.qvec_at(V.qvec_scale(c, b), j), V.qvec_at(V.qvec_lincomb(cols, ur, Br), j)),
        V.qvec_at(V.qvec_add(V.qvec_scale(c, b), V.qvec_lincomb(cols, ur, Br)), j),
        B.Q.eq_trans(V.qdot(Con{c, ur}, colj),
          B.Q.add(B.Q.mul(c, V.qvec_at(b, j)), V.qdot(ur, mat_row(Mat.mat_transpose(cols, Br), j))),
          B.Q.add(V.qvec_at(V.qvec_scale(c, b), j), V.qvec_at(V.qvec_lincomb(cols, ur, Br), j)), h1, h2),
        B.Q.eq_sym(V.qvec_at(V.qvec_add(V.qvec_scale(c, b), V.qvec_lincomb(cols, ur, Br)), j),
          B.Q.add(V.qvec_at(V.qvec_scale(c, b), j), V.qvec_at(V.qvec_lincomb(cols, ur, Br), j)),
          qvec_at_add(V.qvec_scale(c, b), V.qvec_lincomb(cols, ur, Br), hlen_eq, j)))

type MulRowLincombEnv is Data:
  MkMulRowLincombEnv{k: Nat, cols: Nat, u: V.QVec(), B: V.QMat(),
    hu: {V.qvec_len(u) == k : Nat}, hb: Mat.mat_shape(k, cols, B)}

def MulRowLincombEnv.c(+e: MulRowLincombEnv) -> Nat:
  match e:
    case MkMulRowLincombEnv{_, cols, _, _, _, _}: cols

def MulRowLincombEnv.lhs(+e: MulRowLincombEnv) -> V.QVec():
  match e:
    case MkMulRowLincombEnv{_, cols, u, B, _, _}: Mat.mat_mul_row(u, Mat.mat_transpose(cols, B))

def MulRowLincombEnv.rhs(+e: MulRowLincombEnv) -> V.QVec():
  match e:
    case MkMulRowLincombEnv{_, cols, u, B, _, _}: V.qvec_lincomb(cols, u, B)

def mul_row_lincomb.entry(+e: MulRowLincombEnv, +j: Nat, hj: N.NatLt(j, MulRowLincombEnv.c(e))) ->
  B.Q.eq(V.qvec_at(MulRowLincombEnv.lhs(e), j), V.qvec_at(MulRowLincombEnv.rhs(e), j)):
  match e hj:
    case MkMulRowLincombEnv{k, cols, u, B, hu, hb} hj0:
      B.Q.eq_trans(V.qvec_at(Mat.mat_mul_row(u, Mat.mat_transpose(cols, B)), j),
        V.qdot(u, mat_row(Mat.mat_transpose(cols, B), j)),
        V.qvec_at(V.qvec_lincomb(cols, u, B), j),
        qvec_at_mul_row(u, Mat.mat_transpose(cols, B), j),
        qdot_eq_at_lincomb(k, cols, u, B, j, hu, hb, hj0))

def mat_mul_row_eq_lincomb(+k: Nat, +cols: Nat, +u: V.QVec(), +B: V.QMat(),
  +hu: {V.qvec_len(u) == k : Nat}, +hb: Mat.mat_shape(k, cols, B)) ->
  V.qvec_eq(Mat.mat_mul_row(u, Mat.mat_transpose(cols, B)), V.qvec_lincomb(cols, u, B)):
  qvec_eq_of_at_lt(~MulRowLincombEnv, ~MulRowLincombEnv.c, ~MulRowLincombEnv.lhs, ~MulRowLincombEnv.rhs,
    ~mul_row_lincomb.entry, MkMulRowLincombEnv{k, cols, u, B, hu, hb},
    Equal.trans(Nat, V.qvec_len(Mat.mat_mul_row(u, Mat.mat_transpose(cols, B))),
      mat_rows(Mat.mat_transpose(cols, B)), cols,
      Mat.mat_mul_row_len(u, Mat.mat_transpose(cols, B)),
      Mat.mat_transpose_rows(cols, B)),
    V.qvec_lincomb_len(cols, u, B, mat_shape_all_len(k, cols, B, hb)))

def qvec_drop_at0_eq_tail(+v: V.QVec()) -> {qvec_drop_at(v, 0n) == V.qvec_tail(v) : V.QVec()}:
  match v:
    case Nil{}: {==}
    case Con{_, _}: {==}

def mat_drop_col0_eq_drop_col(+M: V.QMat()) -> {mat_drop_col(M, 0n) == V.mat_drop_col0(M) : V.QMat()}:
  match M:
    case Nil{}: {==}
    case Con{+r, +rest}:
      Equal.trans(V.QMat(),
        Con{qvec_drop_at(r, 0n), mat_drop_col(rest, 0n)},
        Con{V.qvec_tail(r), mat_drop_col(rest, 0n)},
        Con{V.qvec_tail(r), V.mat_drop_col0(rest)},
        Equal.cong(V.QVec(), V.QMat(), t => Con{t, mat_drop_col(rest, 0n)}, qvec_drop_at(r, 0n), V.qvec_tail(r), qvec_drop_at0_eq_tail(r)),
        Equal.cong(V.QMat(), V.QMat(), t => Con{V.qvec_tail(r), t}, mat_drop_col(rest, 0n), V.mat_drop_col0(rest), mat_drop_col0_eq_drop_col(rest)))

def mat_mul_col0_zero_tail(+r: Nat, +m: Nat, +cols: Nat, +tailA: V.QMat(), +b0: V.QVec(), +Bp: V.QMat(),
  ht: Mat.mat_shape(r, 1n+m, tailA), +hz: V.AllZero(V.mat_col0(tailA)),
  +hb0: {V.qvec_len(b0) == cols : Nat}, +hBp: Mat.mat_shape(m, cols, Bp)) ->
  Mat.mat_eq(Mat.mat_mul(cols, tailA, Con{b0, Bp}), Mat.mat_mul(cols, mat_drop_col(tailA, 0n), Bp)):
  match r tailA ht hz:
    case 0n Nil{} _ _: Unit{}
    case 0n Con{_, rest} B.AndIntro{h0, _} _:
      B.Empty.elim(Mat.mat_eq(Mat.mat_mul(cols, tailA, Con{b0, Bp}), Mat.mat_mul(cols, mat_drop_col(tailA, 0n), Bp)),
        N.nat_succ_ne_zero(mat_rows(rest), h0))
    case 1n+r1 Nil{} B.AndIntro{h0, _} _:
      B.Empty.elim(Mat.mat_eq(Nil{}, Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+row, +rest} B.AndIntro{hr1, B.AndIntro{+hrow_len, +hrest_all}} B.AndIntro{hz0, +hzr}:
      +hB_shape = {B.AndIntro{
        Equal.cong(Nat, Nat, t => 1n+t, mat_rows(Bp), m, mat_shape_rows(m, cols, Bp, hBp)),
        B.AndIntro{hb0, mat_shape_all_len(m, cols, Bp, hBp)}} : Mat.mat_shape(1n+m, cols, Con{b0, Bp})}
      +hrest_shape = {B.AndIntro{N.nat_succ_inj(mat_rows(rest), r1, hr1), hrest_all} : Mat.mat_shape(r1, 1n+m, rest)}
      +hrow_cons = qvec_cons_head_tail(m, row, hrow_len)
      +hrow_tl_len = V.qvec_tail_len(m, row, hrow_len)
      +hdrop0_eq = qvec_drop_at0_eq_tail(row)
      +h0_len = Equal.trans(Nat, V.qvec_len(V.qvec_scale(V.qvec_head(row), b0)), V.qvec_len(b0), cols,
        V.qvec_scale_len(V.qvec_head(row), b0), hb0)
      +hlc_len = V.qvec_lincomb_len(cols, V.qvec_tail(row), Bp, mat_shape_all_len(m, cols, Bp, hBp))
      +hlen_eq = Equal.trans(Nat, V.qvec_len(V.qvec_scale(V.qvec_head(row), b0)), cols,
        V.qvec_len(V.qvec_lincomb(cols, V.qvec_tail(row), Bp)),
        h0_len, Equal.sym(Nat, V.qvec_len(V.qvec_lincomb(cols, V.qvec_tail(row), Bp)), cols, hlc_len))
      +hrow_eq = V.qvec_eq_trans(
        Mat.mat_mul_row(row, Mat.mat_transpose(cols, Con{b0, Bp})),
        V.qvec_lincomb(cols, V.qvec_tail(row), Bp),
        Mat.mat_mul_row(qvec_drop_at(row, 0n), Mat.mat_transpose(cols, Bp)),
        V.qvec_eq_trans(
          Mat.mat_mul_row(row, Mat.mat_transpose(cols, Con{b0, Bp})),
          V.qvec_lincomb(cols, row, Con{b0, Bp}),
          V.qvec_lincomb(cols, V.qvec_tail(row), Bp),
          mat_mul_row_eq_lincomb(1n+m, cols, row, Con{b0, Bp}, hrow_len, hB_shape),
          V.qvec_eq_trans(
            V.qvec_lincomb(cols, row, Con{b0, Bp}),
            V.qvec_add(V.qvec_scale(V.qvec_head(row), b0), V.qvec_lincomb(cols, V.qvec_tail(row), Bp)),
            V.qvec_lincomb(cols, V.qvec_tail(row), Bp),
            V.qvec_eq_of_eq(V.qvec_lincomb(cols, row, Con{b0, Bp}),
              V.qvec_add(V.qvec_scale(V.qvec_head(row), b0), V.qvec_lincomb(cols, V.qvec_tail(row), Bp)),
              Equal.cong(V.QVec(), V.QVec(), t => V.qvec_lincomb(cols, t, Con{b0, Bp}),
                row, Con{V.qvec_head(row), V.qvec_tail(row)}, hrow_cons)),
            V.qvec_add_all_zero_l(V.qvec_scale(V.qvec_head(row), b0), V.qvec_lincomb(cols, V.qvec_tail(row), Bp),
              hlen_eq, V.qvec_scale_zero_all_zero(V.qvec_head(row), b0, hz0)))),
        V.qvec_eq_trans(
          V.qvec_lincomb(cols, V.qvec_tail(row), Bp),
          Mat.mat_mul_row(V.qvec_tail(row), Mat.mat_transpose(cols, Bp)),
          Mat.mat_mul_row(qvec_drop_at(row, 0n), Mat.mat_transpose(cols, Bp)),
          V.qvec_eq_sym(Mat.mat_mul_row(V.qvec_tail(row), Mat.mat_transpose(cols, Bp)),
            V.qvec_lincomb(cols, V.qvec_tail(row), Bp),
            mat_mul_row_eq_lincomb(m, cols, V.qvec_tail(row), Bp, hrow_tl_len, hBp)),
          V.qvec_eq_of_eq(Mat.mat_mul_row(V.qvec_tail(row), Mat.mat_transpose(cols, Bp)),
            Mat.mat_mul_row(qvec_drop_at(row, 0n), Mat.mat_transpose(cols, Bp)),
            Equal.cong(V.QVec(), V.QVec(), t => Mat.mat_mul_row(t, Mat.mat_transpose(cols, Bp)),
              V.qvec_tail(row), qvec_drop_at(row, 0n),
              Equal.sym(V.QVec(), qvec_drop_at(row, 0n), V.qvec_tail(row), hdrop0_eq)))))
      B.AndIntro{hrow_eq, mat_mul_col0_zero_tail(r1, m, cols, rest, b0, Bp, hrest_shape, hzr, hb0, hBp)}

# --- Pivot reduction helper shared by `mat_det_mul` and `mat_det_transpose` ---

def mat_row_append_mid(+left: V.QMat(), +piv: V.QVec(), +right: V.QMat()) ->
  {mat_row(V.list_append(V.QVec(), left, Con{piv, right}), mat_rows(left)) == piv : V.QVec()}:
  match left:
    case Nil{}: {==}
    case Con{_, rest}: mat_row_append_mid(rest, piv, right)

def nat_lt_of_append_mid(+left: V.QMat(), +piv: V.QVec(), +right: V.QMat(), +n: Nat,
  h: {mat_rows(V.list_append(V.QVec(), left, Con{piv, right})) == n : Nat}) -> N.NatLt(mat_rows(left), n):
  +h1 = Equal.trans(Nat, Nat.add(mat_rows(left), 1n+mat_rows(right)),
    mat_rows(V.list_append(V.QVec(), left, Con{piv, right})), n,
    Equal.sym(Nat, mat_rows(V.list_append(V.QVec(), left, Con{piv, right})),
      Nat.add(mat_rows(left), 1n+mat_rows(right)), V.list_len_append(V.QVec(), left, Con{piv, right})), h)
  +h2 = Equal.trans(Nat, Nat.add(1n+mat_rows(left), mat_rows(right)),
    Nat.add(mat_rows(left), 1n+mat_rows(right)), n,
    Equal.sym(Nat, Nat.add(mat_rows(left), 1n+mat_rows(right)), 1n+Nat.add(mat_rows(left), mat_rows(right)),
      N.nat_add_succ_r(mat_rows(left), mat_rows(right))), h1)
  B.ExIntro{mat_rows(right), h2}

type ElimBelowEnv is Data:
  MkElimBelowEnv{m: Nat, A1: V.QMat(), a0: B.Q, inv_a: B.Q,
    ha1: Mat.mat_shape(1n+m, 1n+m, A1), ha0: {Mat.mat_at(A1, 0n, 0n) == a0 : B.Q},
    hinv: B.Q.eq(B.Q.mul(a0, inv_a), B.Q.one())}

def elim_cs(+A1: V.QMat(), +inv_a: B.Q) -> V.QVec():
  V.qvec_scale(B.Q.neg(inv_a), V.mat_col0(mat_drop_row(A1, 0n)))

def elim_cs_len(+m: Nat, +A1: V.QMat(), +inv_a: B.Q, +ha1: Mat.mat_shape(1n+m, 1n+m, A1)) ->
  {V.qvec_len(elim_cs(A1, inv_a)) == m : Nat}:
  Equal.trans(Nat, V.qvec_len(elim_cs(A1, inv_a)), V.qvec_len(V.mat_col0(mat_drop_row(A1, 0n))), m,
    V.qvec_scale_len(B.Q.neg(inv_a), V.mat_col0(mat_drop_row(A1, 0n))),
    Equal.trans(Nat, V.qvec_len(V.mat_col0(mat_drop_row(A1, 0n))), mat_rows(mat_drop_row(A1, 0n)), m,
      V.mat_col0_len(mat_drop_row(A1, 0n)),
      mat_shape_rows(m, 1n+m, mat_drop_row(A1, 0n), mat_shape_drop_row(m, 1n+m, A1, 0n, ha1, nat_lt_zero_succ(m)))))

def ElimBelowEnv.len(+e: ElimBelowEnv) -> Nat:
  match e:
    case MkElimBelowEnv{m, _, _, _, _, _, _}: m

def ElimBelowEnv.vec(+e: ElimBelowEnv) -> V.QVec():
  match e:
    case MkElimBelowEnv{m, A1, _, inv_a, _, _, _}:
      V.mat_col0(mat_drop_row(Mat.mat_mul(1n+m, mat_elim_lower(m, elim_cs(A1, inv_a)), A1), 0n))

def elim_cancel_zero(+x: B.Q, +a0: B.Q, +inv_a: B.Q, hinv: B.Q.eq(B.Q.mul(a0, inv_a), B.Q.one())) ->
  B.Q.eq(B.Q.add(x, B.Q.mul(B.Q.mul(B.Q.neg(inv_a), x), a0)), B.Q.zero()):
  +env = {Con{x, Con{a0, Con{inv_a, Nil{}}}} : R.QEnv()}
  +h1 = R.Ring.q_eq(env,
    R.QAdd{R.QV{0}, R.QMul{R.QMul{R.QNeg{R.QV{2}}, R.QV{0}}, R.QV{1}}},
    R.QMul{R.QV{0}, R.QAdd{R.QC{B.Q.one()}, R.QNeg{R.QMul{R.QV{1}, R.QV{2}}}}},
    {==})
  B.Q.eq_trans(B.Q.add(x, B.Q.mul(B.Q.mul(B.Q.neg(inv_a), x), a0)),
    B.Q.mul(x, B.Q.add(B.Q.one(), B.Q.neg(B.Q.mul(a0, inv_a)))), B.Q.zero(),
    h1,
    B.Q.eq_trans(B.Q.mul(x, B.Q.add(B.Q.one(), B.Q.neg(B.Q.mul(a0, inv_a)))),
      B.Q.mul(x, B.Q.zero()), B.Q.zero(),
      B.Q.mul_congr_r(x, B.Q.add(B.Q.one(), B.Q.neg(B.Q.mul(a0, inv_a))), B.Q.zero(),
        B.Q.eq_trans(B.Q.add(B.Q.one(), B.Q.neg(B.Q.mul(a0, inv_a))),
          B.Q.add(B.Q.one(), B.Q.neg(B.Q.one())), B.Q.zero(),
          B.Q.add_congr(B.Q.one(), B.Q.one(), B.Q.neg(B.Q.mul(a0, inv_a)), B.Q.neg(B.Q.one()),
            B.Q.eq_refl(B.Q.one()),
            B.Q.neg_congr(B.Q.mul(a0, inv_a), B.Q.one(), hinv)),
          {==})),
      B.Q.mul_zero_r(x)))

def elim_below.entry(+e: ElimBelowEnv, +i: Nat, hi: N.NatLt(i, ElimBelowEnv.len(e))) ->
  B.Q.eq(V.qvec_at(ElimBelowEnv.vec(e), i), B.Q.zero()):
  match e hi:
    case MkElimBelowEnv{m, A1, a0, inv_a, ha1, ha0, hinv} +hi0:
      +cs = elim_cs(A1, inv_a)
      +hcs = elim_cs_len(m, A1, inv_a, ha1)
      +L = mat_elim_lower(m, cs)
      +A2 = Mat.mat_mul(1n+m, L, A1)
      +heq = mat_elim_lower_mul_eq(m, 1n+m, cs, A1, hcs, ha1)
      +h1 = q_eq_of_eq(V.qvec_at(V.mat_col0(mat_drop_row(A2, 0n)), i), Mat.mat_at(A2, 1n+i, 0n),
        Equal.trans(B.Q, V.qvec_at(V.mat_col0(mat_drop_row(A2, 0n)), i),
          Mat.mat_at(mat_drop_row(A2, 0n), i, 0n), Mat.mat_at(A2, 1n+i, 0n),
          Mat.qvec_at_col0(mat_drop_row(A2, 0n), i),
          mat_at_drop_row(A2, 0n, i, 0n)))
      +h2 = Mat.mat_at_eq_of_eq(A2, mat_apply_elim_rows(A1, 0n, cs), heq, 1n+i, 0n)
      +hrow = mat_row_apply_elim_ge(m, m, A1, 0n, cs, i, mat_shape_rows(1n+m, 1n+m, A1, ha1), hcs, N.nat_le_refl(m), hi0)
      +hi_s = nat_lt_succ_mono(i, m, hi0)
      +hri_len = mat_row_len(1n+m, 1n+m, A1, ha1, 1n+i, hi_s)
      +hr0_len = mat_row_len(1n+m, 1n+m, A1, ha1, 0n, nat_lt_zero_succ(m))
      +hcr0_len = Equal.trans(Nat, V.qvec_len(V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n))),
        V.qvec_len(mat_row(A1, 0n)), 1n+m, V.qvec_scale_len(V.qvec_at(cs, i), mat_row(A1, 0n)), hr0_len)
      +hlen_eq = Equal.trans(Nat, V.qvec_len(mat_row(A1, 1n+i)), 1n+m,
        V.qvec_len(V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n))),
        hri_len, Equal.sym(Nat, V.qvec_len(V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n))), 1n+m, hcr0_len))
      +h3 = B.Q.eq_trans(
        Mat.mat_at(mat_apply_elim_rows(A1, 0n, cs), 1n+i, 0n),
        V.qvec_at(V.qvec_add(mat_row(A1, 1n+i), V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n))), 0n),
        B.Q.add(Mat.mat_at(A1, 1n+i, 0n), B.Q.mul(B.Q.mul(B.Q.neg(inv_a), Mat.mat_at(A1, 1n+i, 0n)), a0)),
        q_eq_of_eq(Mat.mat_at(mat_apply_elim_rows(A1, 0n, cs), 1n+i, 0n),
          V.qvec_at(V.qvec_add(mat_row(A1, 1n+i), V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n))), 0n),
          Equal.trans(B.Q, Mat.mat_at(mat_apply_elim_rows(A1, 0n, cs), 1n+i, 0n),
            V.qvec_at(mat_row(mat_apply_elim_rows(A1, 0n, cs), 1n+i), 0n),
            V.qvec_at(V.qvec_add(mat_row(A1, 1n+i), V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n))), 0n),
            mat_at_eq_row_at(mat_apply_elim_rows(A1, 0n, cs), 1n+i, 0n),
            Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, 0n),
              mat_row(mat_apply_elim_rows(A1, 0n, cs), 1n+i),
              V.qvec_add(mat_row(A1, 1n+i), V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n))), hrow))),
        B.Q.eq_trans(
          V.qvec_at(V.qvec_add(mat_row(A1, 1n+i), V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n))), 0n),
          B.Q.add(V.qvec_at(mat_row(A1, 1n+i), 0n), V.qvec_at(V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n)), 0n)),
          B.Q.add(Mat.mat_at(A1, 1n+i, 0n), B.Q.mul(B.Q.mul(B.Q.neg(inv_a), Mat.mat_at(A1, 1n+i, 0n)), a0)),
          qvec_at_add(mat_row(A1, 1n+i), V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n)), hlen_eq, 0n),
          B.Q.add_congr(
            V.qvec_at(mat_row(A1, 1n+i), 0n), Mat.mat_at(A1, 1n+i, 0n),
            V.qvec_at(V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n)), 0n),
            B.Q.mul(B.Q.mul(B.Q.neg(inv_a), Mat.mat_at(A1, 1n+i, 0n)), a0),
            q_eq_of_eq(V.qvec_at(mat_row(A1, 1n+i), 0n), Mat.mat_at(A1, 1n+i, 0n),
              Equal.sym(B.Q, Mat.mat_at(A1, 1n+i, 0n), V.qvec_at(mat_row(A1, 1n+i), 0n), mat_at_eq_row_at(A1, 1n+i, 0n))),
            B.Q.eq_trans(
              V.qvec_at(V.qvec_scale(V.qvec_at(cs, i), mat_row(A1, 0n)), 0n),
              B.Q.mul(V.qvec_at(cs, i), V.qvec_at(mat_row(A1, 0n), 0n)),
              B.Q.mul(B.Q.mul(B.Q.neg(inv_a), Mat.mat_at(A1, 1n+i, 0n)), a0),
              qvec_at_scale(V.qvec_at(cs, i), mat_row(A1, 0n), 0n),
              B.Q.mul_congr(
                V.qvec_at(cs, i), B.Q.mul(B.Q.neg(inv_a), Mat.mat_at(A1, 1n+i, 0n)),
                V.qvec_at(mat_row(A1, 0n), 0n), a0,
                B.Q.eq_trans(V.qvec_at(cs, i),
                  B.Q.mul(B.Q.neg(inv_a), V.qvec_at(V.mat_col0(mat_drop_row(A1, 0n)), i)),
                  B.Q.mul(B.Q.neg(inv_a), Mat.mat_at(A1, 1n+i, 0n)),
                  qvec_at_scale(B.Q.neg(inv_a), V.mat_col0(mat_drop_row(A1, 0n)), i),
                  B.Q.mul_congr_r(B.Q.neg(inv_a), V.qvec_at(V.mat_col0(mat_drop_row(A1, 0n)), i), Mat.mat_at(A1, 1n+i, 0n),
                    q_eq_of_eq(V.qvec_at(V.mat_col0(mat_drop_row(A1, 0n)), i), Mat.mat_at(A1, 1n+i, 0n),
                      Equal.trans(B.Q, V.qvec_at(V.mat_col0(mat_drop_row(A1, 0n)), i),
                        Mat.mat_at(mat_drop_row(A1, 0n), i, 0n), Mat.mat_at(A1, 1n+i, 0n),
                        Mat.qvec_at_col0(mat_drop_row(A1, 0n), i), mat_at_drop_row(A1, 0n, i, 0n))))),
                q_eq_of_eq(V.qvec_at(mat_row(A1, 0n), 0n), a0,
                  Equal.trans(B.Q, V.qvec_at(mat_row(A1, 0n), 0n), Mat.mat_at(A1, 0n, 0n), a0,
                    Equal.sym(B.Q, Mat.mat_at(A1, 0n, 0n), V.qvec_at(mat_row(A1, 0n), 0n), mat_at_eq_row_at(A1, 0n, 0n)),
                    ha0)))))))
      B.Q.eq_trans(V.qvec_at(V.mat_col0(mat_drop_row(A2, 0n)), i),
        B.Q.add(Mat.mat_at(A1, 1n+i, 0n), B.Q.mul(B.Q.mul(B.Q.neg(inv_a), Mat.mat_at(A1, 1n+i, 0n)), a0)),
        B.Q.zero(),
        B.Q.eq_trans(V.qvec_at(V.mat_col0(mat_drop_row(A2, 0n)), i),
          Mat.mat_at(mat_apply_elim_rows(A1, 0n, cs), 1n+i, 0n),
          B.Q.add(Mat.mat_at(A1, 1n+i, 0n), B.Q.mul(B.Q.mul(B.Q.neg(inv_a), Mat.mat_at(A1, 1n+i, 0n)), a0)),
          B.Q.eq_trans(V.qvec_at(V.mat_col0(mat_drop_row(A2, 0n)), i), Mat.mat_at(A2, 1n+i, 0n),
            Mat.mat_at(mat_apply_elim_rows(A1, 0n, cs), 1n+i, 0n), h1, h2),
          h3),
        elim_cancel_zero(Mat.mat_at(A1, 1n+i, 0n), a0, inv_a, hinv))

def elim_col0_below_zero(+m: Nat, +A1: V.QMat(), +a0: B.Q, +inv_a: B.Q,
  +ha1: Mat.mat_shape(1n+m, 1n+m, A1), +ha0: {Mat.mat_at(A1, 0n, 0n) == a0 : B.Q},
  +hinv: B.Q.eq(B.Q.mul(a0, inv_a), B.Q.one())) ->
  V.AllZero(V.mat_col0(mat_drop_row(Mat.mat_mul(1n+m, mat_elim_lower(m, elim_cs(A1, inv_a)), A1), 0n))):
  +cs = elim_cs(A1, inv_a)
  +hcs = elim_cs_len(m, A1, inv_a, ha1)
  +hA2 = Mat.mat_shape_mul(1n+m, 1n+m, 1n+m, mat_elim_lower(m, cs), A1, mat_shape_elim_lower(m, cs, hcs), ha1)
  +hlen = Equal.trans(Nat,
    V.qvec_len(V.mat_col0(mat_drop_row(Mat.mat_mul(1n+m, mat_elim_lower(m, cs), A1), 0n))),
    mat_rows(mat_drop_row(Mat.mat_mul(1n+m, mat_elim_lower(m, cs), A1), 0n)), m,
    V.mat_col0_len(mat_drop_row(Mat.mat_mul(1n+m, mat_elim_lower(m, cs), A1), 0n)),
    mat_shape_rows(m, 1n+m, mat_drop_row(Mat.mat_mul(1n+m, mat_elim_lower(m, cs), A1), 0n),
      mat_shape_drop_row(m, 1n+m, Mat.mat_mul(1n+m, mat_elim_lower(m, cs), A1), 0n, hA2, nat_lt_zero_succ(m))))
  all_zero_of_at_lt(~ElimBelowEnv, ~ElimBelowEnv.len, ~ElimBelowEnv.vec, ~elim_below.entry,
    MkElimBelowEnv{m, A1, a0, inv_a, ha1, ha0, hinv}, hlen)

type PivotReduced<-m: Nat, -A: V.QMat()> is Data:
  PRZeroCol0{hz: V.AllZero(V.mat_col0(A))}
  PRElimNoSwap{
    cs: V.QVec(),
    hcs: {V.qvec_len(cs) == m : Nat},
    hbelow: V.AllZero(V.mat_col0(mat_drop_row(Mat.mat_mul(1n+m, mat_elim_lower(m, cs), A), 0n)))
  }
  PRElimSwap{
    p1: Nat,
    hp: N.NatLt(1n+p1, 1n+m),
    cs: V.QVec(),
    hcs: {V.qvec_len(cs) == m : Nat},
    hbelow: V.AllZero(V.mat_col0(mat_drop_row(Mat.mat_mul(1n+m, mat_elim_lower(m, cs), mat_swap_rows(A, 0n, 1n+p1)), 0n)))
  }

def pivot_reduce.inv_noswap(+m: Nat, +A: V.QMat(), +a0: B.Q, +ha: Mat.mat_shape(1n+m, 1n+m, A),
  +ha0: {Mat.mat_at(A, 0n, 0n) == a0 : B.Q},
  w: B.PEx<&2, &2, B.Q, inv => B.Q.eq(B.Q.mul(a0, inv), B.Q.one())>) -> PivotReduced<m, A>:
  match w:
    case B.ExIntro{+inv_a, +hinv}:
      PRElimNoSwap{elim_cs(A, inv_a), elim_cs_len(m, A, inv_a, ha),
        elim_col0_below_zero(m, A, a0, inv_a, ha, ha0, hinv)}

def pivot_reduce.inv_swap(+m: Nat, +A: V.QMat(), +p1: Nat, +a0: B.Q, +ha: Mat.mat_shape(1n+m, 1n+m, A),
  +hp: N.NatLt(1n+p1, 1n+m), +ha0: {Mat.mat_at(mat_swap_rows(A, 0n, 1n+p1), 0n, 0n) == a0 : B.Q},
  w: B.PEx<&2, &2, B.Q, inv => B.Q.eq(B.Q.mul(a0, inv), B.Q.one())>) -> PivotReduced<m, A>:
  match w:
    case B.ExIntro{+inv_a, +hinv}:
      +A1 = mat_swap_rows(A, 0n, 1n+p1)
      +ha1 = mat_shape_swap_rows(1n+m, 1n+m, A, 0n, 1n+p1, ha, nat_lt_zero_succ(m), hp)
      PRElimSwap{p1, hp, elim_cs(A1, inv_a), elim_cs_len(m, A1, inv_a, ha1),
        elim_col0_below_zero(m, A1, a0, inv_a, ha1, ha0, hinv)}

def pivot_reduce.found(+m: Nat, +A: V.QMat(), +ha: Mat.mat_shape(1n+m, 1n+m, A),
  +p: Nat, +piv: V.QVec(), +hp: N.NatLt(p, 1n+m), +hrowp: {mat_row(A, p) == piv : V.QVec()},
  hpiv: V.QNonZero(V.qvec_head(piv))) -> PivotReduced<m, A>:
  match p hp hrowp:
    case 0n _ hr0:
      +ha0 = Equal.trans(B.Q, Mat.mat_at(A, 0n, 0n), V.qvec_at(piv, 0n), V.qvec_head(piv),
        Equal.trans(B.Q, Mat.mat_at(A, 0n, 0n), V.qvec_at(mat_row(A, 0n), 0n), V.qvec_at(piv, 0n),
          mat_at_eq_row_at(A, 0n, 0n),
          Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, 0n), mat_row(A, 0n), piv, hr0)),
        Equal.sym(B.Q, V.qvec_head(piv), V.qvec_at(piv, 0n), qvec_head_eq_at0(piv)))
      pivot_reduce.inv_noswap(m, A, V.qvec_head(piv), ha, ha0, q_inv_ex(V.qvec_head(piv), hpiv))
    case 1n+p1 hp1 hrp:
      +A1 = mat_swap_rows(A, 0n, 1n+p1)
      +hA1_row0 = Equal.trans(V.QVec(), mat_row(A1, 0n), mat_row(A, 1n+p1), piv,
        mat_row_swap_rows_i(1n+m, A, 0n, 1n+p1, mat_shape_rows(1n+m, 1n+m, A, ha), nat_lt_zero_succ(m),
          he => N.nat_zero_ne_succ(p1, he)),
        hrp)
      +ha0 = Equal.trans(B.Q, Mat.mat_at(A1, 0n, 0n), V.qvec_at(piv, 0n), V.qvec_head(piv),
        Equal.trans(B.Q, Mat.mat_at(A1, 0n, 0n), V.qvec_at(mat_row(A1, 0n), 0n), V.qvec_at(piv, 0n),
          mat_at_eq_row_at(A1, 0n, 0n),
          Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, 0n), mat_row(A1, 0n), piv, hA1_row0)),
        Equal.sym(B.Q, V.qvec_head(piv), V.qvec_at(piv, 0n), qvec_head_eq_at0(piv)))
      pivot_reduce.inv_swap(m, A, p1, V.qvec_head(piv), ha, hp1, ha0, q_inv_ex(V.qvec_head(piv), hpiv))

def pivot_reduce.step(+m: Nat, +A: V.QMat(), +ha: Mat.mat_shape(1n+m, 1n+m, A), sp: V.PivotSplit<A>) ->
  PivotReduced<m, A>:
  match sp:
    case V.AllHeadZero{hz}: PRZeroCol0{hz}
    case V.FoundPivot{+left, +piv, +right, hpiv, +heq}:
      +hrows = Equal.trans(Nat, mat_rows(V.list_append(V.QVec(), left, Con{piv, right})), mat_rows(A), 1n+m,
        Equal.cong(V.QMat(), Nat, t => mat_rows(t), V.list_append(V.QVec(), left, Con{piv, right}), A, heq),
        mat_shape_rows(1n+m, 1n+m, A, ha))
      +hp = nat_lt_of_append_mid(left, piv, right, 1n+m, hrows)
      +hrowp = Equal.trans(V.QVec(), mat_row(A, mat_rows(left)),
        mat_row(V.list_append(V.QVec(), left, Con{piv, right}), mat_rows(left)), piv,
        Equal.cong(V.QMat(), V.QVec(), t => mat_row(t, mat_rows(left)), A,
          V.list_append(V.QVec(), left, Con{piv, right}),
          Equal.sym(V.QMat(), V.list_append(V.QVec(), left, Con{piv, right}), A, heq)),
        mat_row_append_mid(left, piv, right))
      pivot_reduce.found(m, A, ha, mat_rows(left), piv, hp, hrowp, hpiv)

def pivot_reduce(+m: Nat, +A: V.QMat(), +ha: Mat.mat_shape(1n+m, 1n+m, A)) -> PivotReduced<m, A>:
  pivot_reduce.step(m, A, ha, V.find_pivot(A))

# --- Reduction of `A * B` to `Con{a*b0 + lincomb(u, B'), A' * B'}` for `mat_det_mul` ---

type MulSignRel<-x1: B.Q, -y1: B.Q, -x2: B.Q, -y2: B.Q> is Data:
  MSPos{h1: B.Q.eq(x1, y1), h2: B.Q.eq(x2, y2)}
  MSNeg{h1: B.Q.eq(x1, B.Q.neg(y1)), h2: B.Q.eq(x2, B.Q.neg(y2))}

type MulStep<-m: Nat, -A: V.QMat(), -B: V.QMat()> is Data:
  MkMulStep{
    A2: V.QMat(),
    a: B.Q,
    u: V.QVec(),
    Ap: V.QMat(),
    b0: V.QVec(),
    Bp: V.QMat(),
    hu: {V.qvec_len(u) == m : Nat},
    hAp: Mat.mat_shape(m, m, Ap),
    hb0: {V.qvec_len(b0) == 1n+m : Nat},
    hBp: Mat.mat_shape(m, 1n+m, Bp),
    hB_eq: {B == Con{b0, Bp} : V.QMat()},
    hdetA2: B.Q.eq(mat_det(A2), B.Q.mul(a, mat_det_n(m, Ap))),
    hmul_eq: Mat.mat_eq(Mat.mat_mul(1n+m, A2, B),
      Con{V.qvec_add(V.qvec_scale(a, b0), V.qvec_lincomb(1n+m, u, Bp)), Mat.mat_mul(1n+m, Ap, Bp)}),
    hrel: MulSignRel<mat_det(A2), mat_det(A), mat_det(Mat.mat_mul(1n+m, A2, B)), mat_det(Mat.mat_mul(1n+m, A, B))>
  }

def mul_step_from_below(+m: Nat, +A: V.QMat(), +A2: V.QMat(), +B: V.QMat(),
  hA2: Mat.mat_shape(1n+m, 1n+m, A2), hB: Mat.mat_shape(1n+m, 1n+m, B),
  +hbelow: V.AllZero(V.mat_col0(mat_drop_row(A2, 0n))),
  hrel: MulSignRel<mat_det(A2), mat_det(A), mat_det(Mat.mat_mul(1n+m, A2, B)), mat_det(Mat.mat_mul(1n+m, A, B))>) ->
  MulStep<m, A, B>:
  match A2 B hA2 hB hbelow:
    case Nil{} _ B.AndIntro{h0, _} _ _:
      B.Empty.elim(MulStep<m, A, B>, N.nat_zero_ne_succ(m, h0))
    case _ Nil{} _ B.AndIntro{h0, _} _:
      B.Empty.elim(MulStep<m, A, B>, N.nat_zero_ne_succ(m, h0))
    case Con{Nil{}, _} _ B.AndIntro{_, B.AndIntro{h0, _}} _ _:
      B.Empty.elim(MulStep<m, A, B>, N.nat_zero_ne_succ(m, h0))
    case Con{Con{+a, +u}, +tailA} Con{+b0, +Bp} B.AndIntro{+hAr, B.AndIntro{+hr0, +htall}} B.AndIntro{+hBr, B.AndIntro{+hb0, +hBpt}} +hbel:
      +hA2_s = {B.AndIntro{hAr, B.AndIntro{hr0, htall}} : Mat.mat_shape(1n+m, 1n+m, Con{Con{a, u}, tailA})}
      +hB_s = {B.AndIntro{hBr, B.AndIntro{hb0, hBpt}} : Mat.mat_shape(1n+m, 1n+m, Con{b0, Bp})}
      +hu = N.nat_succ_inj(V.qvec_len(u), m, hr0)
      +htail_s = {B.AndIntro{N.nat_succ_inj(mat_rows(tailA), m, hAr), htall} : Mat.mat_shape(m, 1n+m, tailA)}
      +hBp_s = {B.AndIntro{N.nat_succ_inj(mat_rows(Bp), m, hBr), hBpt} : Mat.mat_shape(m, 1n+m, Bp)}
      +Ap = mat_drop_col(tailA, 0n)
      +hAp = mat_shape_drop_col(m, m, tailA, 0n, htail_s, nat_lt_zero_succ(m))
      +hdetA2 = B.Q.eq_trans(mat_det(Con{Con{a, u}, tailA}), mat_det_n(1n+m, Con{Con{a, u}, tailA}),
        B.Q.mul(a, mat_det_n(m, Ap)),
        q_eq_of_eq(mat_det(Con{Con{a, u}, tailA}), mat_det_n(1n+m, Con{Con{a, u}, tailA}),
          mat_det_eq_n(1n+m, Con{Con{a, u}, tailA}, hA2_s)),
        mat_det_n_col0_zero_below(m, Con{Con{a, u}, tailA}, hbel))
      +hrow0 = mat_mul_row_eq_lincomb(1n+m, 1n+m, Con{a, u}, Con{b0, Bp}, hr0, hB_s)
      +htail_mul = mat_mul_col0_zero_tail(m, m, 1n+m, tailA, b0, Bp, htail_s, hbel, hb0, hBp_s)
      MkMulStep{Con{Con{a, u}, tailA}, a, u, Ap, b0, Bp, hu, hAp, hb0, hBp_s, {==}, hdetA2,
        B.AndIntro{hrow0, htail_mul}, hrel}

def mul_step_build.step(+m: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: Mat.mat_shape(1n+m, 1n+m, A), +hb: Mat.mat_shape(1n+m, 1n+m, B), pr: PivotReduced<m, A>) ->
  MulStep<m, A, B>:
  match pr:
    case PRZeroCol0{hz}:
      +hbelow = V.all_zero_rew(V.qvec_tail(V.mat_col0(A)), V.mat_col0(mat_drop_row(A, 0n)),
        Equal.sym(V.QVec(), V.mat_col0(mat_drop_row(A, 0n)), V.qvec_tail(V.mat_col0(A)), mat_col0_drop_row0(A)),
        all_zero_tail(V.mat_col0(A), hz))
      mul_step_from_below(m, A, A, B, ha, hb, hbelow,
        MSPos{B.Q.eq_refl(mat_det(A)), B.Q.eq_refl(mat_det(Mat.mat_mul(1n+m, A, B)))})
    case PRElimNoSwap{+cs, +hcs, hbelow}:
      +L = mat_elim_lower(m, cs)
      +hL = mat_shape_elim_lower(m, cs, hcs)
      +A2 = Mat.mat_mul(1n+m, L, A)
      +hA2 = Mat.mat_shape_mul(1n+m, 1n+m, 1n+m, L, A, hL, ha)
      +hdetA2 = mat_det_elim_lower_mul(m, cs, A, hcs, ha)
      +hdetA2B = B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, A2, B)),
        mat_det(Mat.mat_mul(1n+m, L, Mat.mat_mul(1n+m, A, B))), mat_det(Mat.mat_mul(1n+m, A, B)),
        mat_det_congr(Mat.mat_mul(1n+m, A2, B), Mat.mat_mul(1n+m, L, Mat.mat_mul(1n+m, A, B)),
          mat_mul_assoc(1n+m, 1n+m, 1n+m, 1n+m, L, A, B, hL, ha, hb)),
        mat_det_elim_lower_mul(m, cs, Mat.mat_mul(1n+m, A, B), hcs, Mat.mat_shape_mul(1n+m, 1n+m, 1n+m, A, B, ha, hb)))
      mul_step_from_below(m, A, A2, B, hA2, hb, hbelow, MSPos{hdetA2, hdetA2B})
    case PRElimSwap{+p1, +hp, +cs, +hcs, hbelow}:
      +S = mat_swap_mat(1n+m, 0n, 1n+p1)
      +hS = mat_shape_swap_mat(1n+m, 0n, 1n+p1, nat_lt_zero_succ(m), hp)
      +hne = {B.OrL{nat_lt_zero_succ(p1)} : NatNe(0n, 1n+p1)}
      +A1 = mat_swap_rows(A, 0n, 1n+p1)
      +hA1 = mat_shape_swap_rows(1n+m, 1n+m, A, 0n, 1n+p1, ha, nat_lt_zero_succ(m), hp)
      +L = mat_elim_lower(m, cs)
      +hL = mat_shape_elim_lower(m, cs, hcs)
      +A2 = Mat.mat_mul(1n+m, L, A1)
      +hA2 = Mat.mat_shape_mul(1n+m, 1n+m, 1n+m, L, A1, hL, hA1)
      +hdetA2 = B.Q.eq_trans(mat_det(A2), mat_det(A1), B.Q.neg(mat_det(A)),
        mat_det_elim_lower_mul(m, cs, A1, hcs, hA1),
        mat_det_swap_rows(1n+m, A, 0n, 1n+p1, ha, nat_lt_zero_succ(m), hp, he => N.nat_zero_ne_succ(p1, he)))
      +hA1B_eq = Mat.mat_eq_trans(
        Mat.mat_mul(1n+m, A1, B),
        Mat.mat_mul(1n+m, Mat.mat_mul(1n+m, S, A), B),
        mat_swap_rows(Mat.mat_mul(1n+m, A, B), 0n, 1n+p1),
        mat_mul_congr(1n+m, 1n+m, A1, Mat.mat_mul(1n+m, S, A), B, B, hb, hb,
          Mat.mat_eq_sym(Mat.mat_mul(1n+m, S, A), A1, mat_swap_mat_mul(1n+m, 1n+m, A, 0n, 1n+p1, ha, nat_lt_zero_succ(m), hp, hne)),
          Mat.mat_eq_refl(B)),
        Mat.mat_eq_trans(
          Mat.mat_mul(1n+m, Mat.mat_mul(1n+m, S, A), B),
          Mat.mat_mul(1n+m, S, Mat.mat_mul(1n+m, A, B)),
          mat_swap_rows(Mat.mat_mul(1n+m, A, B), 0n, 1n+p1),
          mat_mul_assoc(1n+m, 1n+m, 1n+m, 1n+m, S, A, B, hS, ha, hb),
          mat_swap_mat_mul(1n+m, 1n+m, Mat.mat_mul(1n+m, A, B), 0n, 1n+p1,
            Mat.mat_shape_mul(1n+m, 1n+m, 1n+m, A, B, ha, hb), nat_lt_zero_succ(m), hp, hne)))
      +hdetA2B = B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, A2, B)), mat_det(Mat.mat_mul(1n+m, A1, B)),
        B.Q.neg(mat_det(Mat.mat_mul(1n+m, A, B))),
        B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, A2, B)),
          mat_det(Mat.mat_mul(1n+m, L, Mat.mat_mul(1n+m, A1, B))), mat_det(Mat.mat_mul(1n+m, A1, B)),
          mat_det_congr(Mat.mat_mul(1n+m, A2, B), Mat.mat_mul(1n+m, L, Mat.mat_mul(1n+m, A1, B)),
            mat_mul_assoc(1n+m, 1n+m, 1n+m, 1n+m, L, A1, B, hL, hA1, hb)),
          mat_det_elim_lower_mul(m, cs, Mat.mat_mul(1n+m, A1, B), hcs, Mat.mat_shape_mul(1n+m, 1n+m, 1n+m, A1, B, hA1, hb))),
        B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, A1, B)),
          mat_det(mat_swap_rows(Mat.mat_mul(1n+m, A, B), 0n, 1n+p1)),
          B.Q.neg(mat_det(Mat.mat_mul(1n+m, A, B))),
          mat_det_congr(Mat.mat_mul(1n+m, A1, B), mat_swap_rows(Mat.mat_mul(1n+m, A, B), 0n, 1n+p1), hA1B_eq),
          mat_det_swap_rows(1n+m, Mat.mat_mul(1n+m, A, B), 0n, 1n+p1,
            Mat.mat_shape_mul(1n+m, 1n+m, 1n+m, A, B, ha, hb), nat_lt_zero_succ(m), hp,
            he => N.nat_zero_ne_succ(p1, he))))
      mul_step_from_below(m, A, A2, B, hA2, hb, hbelow, MSNeg{hdetA2, hdetA2B})

def mul_step_build(+m: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: Mat.mat_shape(1n+m, 1n+m, A), +hb: Mat.mat_shape(1n+m, 1n+m, B)) -> MulStep<m, A, B>:
  mul_step_build.step(m, A, B, ha, hb, pivot_reduce(m, A, ha))

def mul_step_finish(+m: Nat, +A: V.QMat(), +A2: V.QMat(), +B: V.QMat(),
  +a: B.Q, +u: V.QVec(), +Ap: V.QMat(), +b0: V.QVec(), +Bp: V.QMat(),
  +hu: {V.qvec_len(u) == m : Nat}, +hAp: Mat.mat_shape(m, m, Ap),
  +hb0: {V.qvec_len(b0) == 1n+m : Nat}, +hBp: Mat.mat_shape(m, 1n+m, Bp),
  +hB_eq: {B == Con{b0, Bp} : V.QMat()},
  hdetA2: B.Q.eq(mat_det(A2), B.Q.mul(a, mat_det_n(m, Ap))),
  hmul_eq: Mat.mat_eq(Mat.mat_mul(1n+m, A2, B),
    Con{V.qvec_add(V.qvec_scale(a, b0), V.qvec_lincomb(1n+m, u, Bp)), Mat.mat_mul(1n+m, Ap, Bp)}),
  hrel: MulSignRel<mat_det(A2), mat_det(A), mat_det(Mat.mat_mul(1n+m, A2, B)), mat_det(Mat.mat_mul(1n+m, A, B))>,
  hcons1: B.Q.eq(mat_det_n(1n+m, Con{b0, Mat.mat_mul(1n+m, Ap, Bp)}),
    B.Q.mul(mat_det_n(m, Ap), mat_det_n(1n+m, Con{b0, Bp}))),
  hcons2: B.Q.eq(mat_det_n(1n+m, Con{V.qvec_lincomb(1n+m, u, Bp), Mat.mat_mul(1n+m, Ap, Bp)}),
    B.Q.mul(mat_det_n(m, Ap), mat_det_n(1n+m, Con{V.qvec_lincomb(1n+m, u, Bp), Bp})))) ->
  B.Q.eq(mat_det(Mat.mat_mul(1n+m, A, B)), B.Q.mul(mat_det(A), mat_det(B))):
  match hrel:
    case MSPos{hA2A, hA2BAB}:
      +P = Mat.mat_mul(1n+m, Ap, Bp)
      +hP = Mat.mat_shape_mul(m, m, 1n+m, Ap, Bp, hAp, hBp)
      +hP_rows = Equal.cong(Nat, Nat, t => 1n+t, mat_rows(P), m, mat_shape_rows(m, 1n+m, P, hP))
      +hlc = V.qvec_lincomb(1n+m, u, Bp)
      +hlc_len = V.qvec_lincomb_len(1n+m, u, Bp, mat_shape_all_len(m, 1n+m, Bp, hBp))
      +hab0_len = Equal.trans(Nat, V.qvec_len(V.qvec_scale(a, b0)), V.qvec_len(b0), 1n+m, V.qvec_scale_len(a, b0), hb0)
      +hlen_eq = Equal.trans(Nat, V.qvec_len(V.qvec_scale(a, b0)), 1n+m, V.qvec_len(hlc),
        hab0_len, Equal.sym(Nat, V.qvec_len(hlc), 1n+m, hlc_len))
      +hB_s = {B.AndIntro{
        Equal.cong(Nat, Nat, t => 1n+t, mat_rows(Bp), m, mat_shape_rows(m, 1n+m, Bp, hBp)),
        B.AndIntro{hb0, mat_shape_all_len(m, 1n+m, Bp, hBp)}} : Mat.mat_shape(1n+m, 1n+m, Con{b0, Bp})}
      +hM_s = {B.AndIntro{hP_rows,
        B.AndIntro{
          Equal.trans(Nat, V.qvec_len(V.qvec_add(V.qvec_scale(a, b0), hlc)), V.qvec_len(V.qvec_scale(a, b0)), 1n+m,
            V.qvec_add_len(V.qvec_scale(a, b0), hlc, hlen_eq), hab0_len),
          mat_shape_all_len(m, 1n+m, P, hP)}} : Mat.mat_shape(1n+m, 1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P})}
      +hB_det = Equal.trans(B.Q, mat_det_n(1n+m, Con{b0, Bp}), mat_det(Con{b0, Bp}), mat_det(B),
        Equal.sym(B.Q, mat_det(Con{b0, Bp}), mat_det_n(1n+m, Con{b0, Bp}), mat_det_eq_n(1n+m, Con{b0, Bp}, hB_s)),
        Equal.cong(V.QMat(), B.Q, t => mat_det(t), Con{b0, Bp}, B, Equal.sym(V.QMat(), B, Con{b0, Bp}, hB_eq)))
      +hterm1 = B.Q.eq_trans(
        mat_det_n(1n+m, Con{V.qvec_scale(a, b0), P}),
        B.Q.mul(a, mat_det_n(1n+m, Con{b0, P})),
        B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)),
        mat_det_go_scale_row(1n+m, 1n+m, 0n, Con{b0, P}, 0n, b0, a, hP_rows, nat_lt_zero_succ(m)),
        B.Q.eq_trans(B.Q.mul(a, mat_det_n(1n+m, Con{b0, P})),
          B.Q.mul(a, B.Q.mul(mat_det_n(m, Ap), mat_det(B))),
          B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)),
          B.Q.mul_congr_r(a, mat_det_n(1n+m, Con{b0, P}), B.Q.mul(mat_det_n(m, Ap), mat_det(B)),
            B.Q.eq_trans(mat_det_n(1n+m, Con{b0, P}), B.Q.mul(mat_det_n(m, Ap), mat_det_n(1n+m, Con{b0, Bp})),
              B.Q.mul(mat_det_n(m, Ap), mat_det(B)), hcons1,
              B.Q.mul_congr_r(mat_det_n(m, Ap), mat_det_n(1n+m, Con{b0, Bp}), mat_det(B),
                q_eq_of_eq(mat_det_n(1n+m, Con{b0, Bp}), mat_det(B), hB_det)))),
          B.Q.eq_sym(B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)),
            B.Q.mul(a, B.Q.mul(mat_det_n(m, Ap), mat_det(B))),
            B.Q.mul_assoc(a, mat_det_n(m, Ap), mat_det(B)))))
      +hterm2 = B.Q.eq_trans(mat_det_n(1n+m, Con{hlc, P}),
        B.Q.mul(mat_det_n(m, Ap), mat_det_n(1n+m, Con{hlc, Bp})), B.Q.zero(),
        hcons2,
        B.Q.eq_trans(B.Q.mul(mat_det_n(m, Ap), mat_det_n(1n+m, Con{hlc, Bp})),
          B.Q.mul(mat_det_n(m, Ap), B.Q.zero()), B.Q.zero(),
          B.Q.mul_congr_r(mat_det_n(m, Ap), mat_det_n(1n+m, Con{hlc, Bp}), B.Q.zero(),
            mat_det_n_row0_lincomb_zero(m, u, Bp, hu, hBp)),
          B.Q.mul_zero_r(mat_det_n(m, Ap))))
      +hA2B = B.Q.eq_trans(
        mat_det(Mat.mat_mul(1n+m, A2, B)),
        mat_det_n(1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
        B.Q.mul(mat_det(A2), mat_det(B)),
        B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, A2, B)),
          mat_det(Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
          mat_det_n(1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
          mat_det_congr(Mat.mat_mul(1n+m, A2, B), Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}, hmul_eq),
          q_eq_of_eq(mat_det(Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
            mat_det_n(1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
            mat_det_eq_n(1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}, hM_s))),
        B.Q.eq_trans(
          mat_det_n(1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
          B.Q.add(mat_det_n(1n+m, Con{V.qvec_scale(a, b0), P}), mat_det_n(1n+m, Con{hlc, P})),
          B.Q.mul(mat_det(A2), mat_det(B)),
          mat_det_go_row_add(1n+m, 1n+m, 0n, Con{b0, P}, 0n, V.qvec_scale(a, b0), hlc, hP_rows, nat_lt_zero_succ(m), hlen_eq),
          B.Q.eq_trans(
            B.Q.add(mat_det_n(1n+m, Con{V.qvec_scale(a, b0), P}), mat_det_n(1n+m, Con{hlc, P})),
            B.Q.add(B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)), B.Q.zero()),
            B.Q.mul(mat_det(A2), mat_det(B)),
            B.Q.add_congr(mat_det_n(1n+m, Con{V.qvec_scale(a, b0), P}), B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)),
              mat_det_n(1n+m, Con{hlc, P}), B.Q.zero(), hterm1, hterm2),
            B.Q.eq_trans(
              B.Q.add(B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)), B.Q.zero()),
              B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)),
              B.Q.mul(mat_det(A2), mat_det(B)),
              B.Q.add_zero_r(B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B))),
              B.Q.mul_congr(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(A2), mat_det(B), mat_det(B),
                B.Q.eq_sym(mat_det(A2), B.Q.mul(a, mat_det_n(m, Ap)), hdetA2), B.Q.eq_refl(mat_det(B)))))))
      B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, A, B)), mat_det(Mat.mat_mul(1n+m, A2, B)), B.Q.mul(mat_det(A), mat_det(B)),
        B.Q.eq_sym(mat_det(Mat.mat_mul(1n+m, A2, B)), mat_det(Mat.mat_mul(1n+m, A, B)), hA2BAB),
        B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, A2, B)), B.Q.mul(mat_det(A2), mat_det(B)), B.Q.mul(mat_det(A), mat_det(B)),
          hA2B, B.Q.mul_congr(mat_det(A2), mat_det(A), mat_det(B), mat_det(B), hA2A, B.Q.eq_refl(mat_det(B)))))
    case MSNeg{hA2A, hA2BAB}:
      +P = Mat.mat_mul(1n+m, Ap, Bp)
      +hP = Mat.mat_shape_mul(m, m, 1n+m, Ap, Bp, hAp, hBp)
      +hP_rows = Equal.cong(Nat, Nat, t => 1n+t, mat_rows(P), m, mat_shape_rows(m, 1n+m, P, hP))
      +hlc = V.qvec_lincomb(1n+m, u, Bp)
      +hlc_len = V.qvec_lincomb_len(1n+m, u, Bp, mat_shape_all_len(m, 1n+m, Bp, hBp))
      +hab0_len = Equal.trans(Nat, V.qvec_len(V.qvec_scale(a, b0)), V.qvec_len(b0), 1n+m, V.qvec_scale_len(a, b0), hb0)
      +hlen_eq = Equal.trans(Nat, V.qvec_len(V.qvec_scale(a, b0)), 1n+m, V.qvec_len(hlc),
        hab0_len, Equal.sym(Nat, V.qvec_len(hlc), 1n+m, hlc_len))
      +hB_s = {B.AndIntro{
        Equal.cong(Nat, Nat, t => 1n+t, mat_rows(Bp), m, mat_shape_rows(m, 1n+m, Bp, hBp)),
        B.AndIntro{hb0, mat_shape_all_len(m, 1n+m, Bp, hBp)}} : Mat.mat_shape(1n+m, 1n+m, Con{b0, Bp})}
      +hM_s = {B.AndIntro{hP_rows,
        B.AndIntro{
          Equal.trans(Nat, V.qvec_len(V.qvec_add(V.qvec_scale(a, b0), hlc)), V.qvec_len(V.qvec_scale(a, b0)), 1n+m,
            V.qvec_add_len(V.qvec_scale(a, b0), hlc, hlen_eq), hab0_len),
          mat_shape_all_len(m, 1n+m, P, hP)}} : Mat.mat_shape(1n+m, 1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P})}
      +hB_det = Equal.trans(B.Q, mat_det_n(1n+m, Con{b0, Bp}), mat_det(Con{b0, Bp}), mat_det(B),
        Equal.sym(B.Q, mat_det(Con{b0, Bp}), mat_det_n(1n+m, Con{b0, Bp}), mat_det_eq_n(1n+m, Con{b0, Bp}, hB_s)),
        Equal.cong(V.QMat(), B.Q, t => mat_det(t), Con{b0, Bp}, B, Equal.sym(V.QMat(), B, Con{b0, Bp}, hB_eq)))
      +hterm1 = B.Q.eq_trans(
        mat_det_n(1n+m, Con{V.qvec_scale(a, b0), P}),
        B.Q.mul(a, mat_det_n(1n+m, Con{b0, P})),
        B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)),
        mat_det_go_scale_row(1n+m, 1n+m, 0n, Con{b0, P}, 0n, b0, a, hP_rows, nat_lt_zero_succ(m)),
        B.Q.eq_trans(B.Q.mul(a, mat_det_n(1n+m, Con{b0, P})),
          B.Q.mul(a, B.Q.mul(mat_det_n(m, Ap), mat_det(B))),
          B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)),
          B.Q.mul_congr_r(a, mat_det_n(1n+m, Con{b0, P}), B.Q.mul(mat_det_n(m, Ap), mat_det(B)),
            B.Q.eq_trans(mat_det_n(1n+m, Con{b0, P}), B.Q.mul(mat_det_n(m, Ap), mat_det_n(1n+m, Con{b0, Bp})),
              B.Q.mul(mat_det_n(m, Ap), mat_det(B)), hcons1,
              B.Q.mul_congr_r(mat_det_n(m, Ap), mat_det_n(1n+m, Con{b0, Bp}), mat_det(B),
                q_eq_of_eq(mat_det_n(1n+m, Con{b0, Bp}), mat_det(B), hB_det)))),
          B.Q.eq_sym(B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)),
            B.Q.mul(a, B.Q.mul(mat_det_n(m, Ap), mat_det(B))),
            B.Q.mul_assoc(a, mat_det_n(m, Ap), mat_det(B)))))
      +hterm2 = B.Q.eq_trans(mat_det_n(1n+m, Con{hlc, P}),
        B.Q.mul(mat_det_n(m, Ap), mat_det_n(1n+m, Con{hlc, Bp})), B.Q.zero(),
        hcons2,
        B.Q.eq_trans(B.Q.mul(mat_det_n(m, Ap), mat_det_n(1n+m, Con{hlc, Bp})),
          B.Q.mul(mat_det_n(m, Ap), B.Q.zero()), B.Q.zero(),
          B.Q.mul_congr_r(mat_det_n(m, Ap), mat_det_n(1n+m, Con{hlc, Bp}), B.Q.zero(),
            mat_det_n_row0_lincomb_zero(m, u, Bp, hu, hBp)),
          B.Q.mul_zero_r(mat_det_n(m, Ap))))
      +hA2B = B.Q.eq_trans(
        mat_det(Mat.mat_mul(1n+m, A2, B)),
        mat_det_n(1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
        B.Q.mul(mat_det(A2), mat_det(B)),
        B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, A2, B)),
          mat_det(Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
          mat_det_n(1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
          mat_det_congr(Mat.mat_mul(1n+m, A2, B), Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}, hmul_eq),
          q_eq_of_eq(mat_det(Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
            mat_det_n(1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
            mat_det_eq_n(1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}, hM_s))),
        B.Q.eq_trans(
          mat_det_n(1n+m, Con{V.qvec_add(V.qvec_scale(a, b0), hlc), P}),
          B.Q.add(mat_det_n(1n+m, Con{V.qvec_scale(a, b0), P}), mat_det_n(1n+m, Con{hlc, P})),
          B.Q.mul(mat_det(A2), mat_det(B)),
          mat_det_go_row_add(1n+m, 1n+m, 0n, Con{b0, P}, 0n, V.qvec_scale(a, b0), hlc, hP_rows, nat_lt_zero_succ(m), hlen_eq),
          B.Q.eq_trans(
            B.Q.add(mat_det_n(1n+m, Con{V.qvec_scale(a, b0), P}), mat_det_n(1n+m, Con{hlc, P})),
            B.Q.add(B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)), B.Q.zero()),
            B.Q.mul(mat_det(A2), mat_det(B)),
            B.Q.add_congr(mat_det_n(1n+m, Con{V.qvec_scale(a, b0), P}), B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)),
              mat_det_n(1n+m, Con{hlc, P}), B.Q.zero(), hterm1, hterm2),
            B.Q.eq_trans(
              B.Q.add(B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)), B.Q.zero()),
              B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B)),
              B.Q.mul(mat_det(A2), mat_det(B)),
              B.Q.add_zero_r(B.Q.mul(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(B))),
              B.Q.mul_congr(B.Q.mul(a, mat_det_n(m, Ap)), mat_det(A2), mat_det(B), mat_det(B),
                B.Q.eq_sym(mat_det(A2), B.Q.mul(a, mat_det_n(m, Ap)), hdetA2), B.Q.eq_refl(mat_det(B)))))))
      q_eq_of_neg_eq(mat_det(Mat.mat_mul(1n+m, A, B)), B.Q.mul(mat_det(A), mat_det(B)),
        B.Q.eq_trans(B.Q.neg(mat_det(Mat.mat_mul(1n+m, A, B))), mat_det(Mat.mat_mul(1n+m, A2, B)),
          B.Q.neg(B.Q.mul(mat_det(A), mat_det(B))),
          B.Q.eq_sym(mat_det(Mat.mat_mul(1n+m, A2, B)), B.Q.neg(mat_det(Mat.mat_mul(1n+m, A, B))), hA2BAB),
          B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, A2, B)), B.Q.mul(B.Q.neg(mat_det(A)), mat_det(B)),
            B.Q.neg(B.Q.mul(mat_det(A), mat_det(B))),
            B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, A2, B)), B.Q.mul(mat_det(A2), mat_det(B)),
              B.Q.mul(B.Q.neg(mat_det(A)), mat_det(B)), hA2B,
              B.Q.mul_congr(mat_det(A2), B.Q.neg(mat_det(A)), mat_det(B), mat_det(B), hA2A, B.Q.eq_refl(mat_det(B)))),
            B.Q.mul_neg_l(mat_det(A), mat_det(B)))))

# Lexicographic combined recursion for `mat_det_mul`:
#   mode = 2n: main `det(A * B) == det(A) * det(B)` at size `n`
#   mode = 1n: scrutinize `MulStep<m, A, B>` at size `1n+m`
#   mode = 0n: `det_go(1n+m, rem, j, Con{r, Ap * Bp}) == det_n(m, Ap) * det_go(1n+m, rem, j, Con{r, Bp})`
def det_mul_arg_ty(+mode: Nat, +n: Nat, +A: V.QMat(), +B: V.QMat()) -> Data:
  match mode n:
    case 1n+0n 1n+m: MulStep<m, A, B>
    case _ _: Unit

def det_mul_res_ty(+mode: Nat, +n: Nat, +rem: Nat, +j: Nat, +r: V.QVec(), +A: V.QMat(), +B: V.QMat()) -> Data:
  match mode n:
    case 0n 1n+m:
      B.Q.eq(mat_det_go(1n+m, rem, j, Con{r, Mat.mat_mul(1n+m, A, B)}),
             B.Q.mul(mat_det_n(m, A), mat_det_go(1n+m, rem, j, Con{r, B})))
    case _ _:
      B.Q.eq(mat_det(Mat.mat_mul(n, A, B)), B.Q.mul(mat_det(A), mat_det(B)))

def det_mul_shape_A(+mode: Nat, +n: Nat, +A: V.QMat()) -> Data:
  match mode n:
    case 0n 1n+m: Mat.mat_shape(m, m, A)
    case _ _: Mat.mat_shape(n, n, A)

def det_mul_shape_B(+mode: Nat, +n: Nat, +B: V.QMat()) -> Data:
  match mode n:
    case 0n 1n+m: Mat.mat_shape(m, 1n+m, B)
    case _ _: Mat.mat_shape(n, n, B)

def mat_det_mul_zero(+A: V.QMat(), +B: V.QMat(),
  +ha: Mat.mat_shape(0n, 0n, A), +hb: Mat.mat_shape(0n, 0n, B)) ->
  B.Q.eq(mat_det(Mat.mat_mul(0n, A, B)), B.Q.mul(mat_det(A), mat_det(B))):
  +hA = q_eq_of_eq(mat_det(A), B.Q.one(), mat_det_eq_n(0n, A, ha))
  +hB = q_eq_of_eq(mat_det(B), B.Q.one(), mat_det_eq_n(0n, B, hb))
  +hAB = q_eq_of_eq(mat_det(Mat.mat_mul(0n, A, B)), B.Q.one(),
    mat_det_eq_n(0n, Mat.mat_mul(0n, A, B), Mat.mat_shape_mul(0n, 0n, 0n, A, B, ha, hb)))
  B.Q.eq_trans(mat_det(Mat.mat_mul(0n, A, B)), B.Q.one(), B.Q.mul(mat_det(A), mat_det(B)), hAB,
    B.Q.eq_sym(B.Q.mul(mat_det(A), mat_det(B)), B.Q.one(),
      B.Q.eq_trans(B.Q.mul(mat_det(A), mat_det(B)), B.Q.mul(B.Q.one(), B.Q.one()), B.Q.one(),
        B.Q.mul_congr(mat_det(A), B.Q.one(), mat_det(B), B.Q.one(), hA, hB),
        B.Q.mul_one_l(B.Q.one()))))

def mat_det_mul.aux(+n: Nat, +mode: Nat, +rem: Nat, +j: Nat, +r: V.QVec(), +A: V.QMat(), +B: V.QMat(),
  +ha: det_mul_shape_A(mode, n, A), +hb: det_mul_shape_B(mode, n, B),
  +hj: N.NatLe(Nat.add(j, rem), n), ms: det_mul_arg_ty(mode, n, A, B)) ->
  det_mul_res_ty(mode, n, rem, j, r, A, B):
  match n mode rem ms:
    case 0n 0n _ _: mat_det_mul_zero(A, B, ha, hb)
    case 0n 1n+_ _ _: mat_det_mul_zero(A, B, ha, hb)
    case 1n+m 0n 0n _:
      B.Q.eq_sym(B.Q.mul(mat_det_n(m, A), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(mat_det_n(m, A)))
    case 1n+m 0n 1n+r1 _:
      +hj_lt = nat_lt_of_add_succ_le(j, r1, 1n+m, hj)
      +hdrop = mat_drop_col_mul(m, m, m, A, B, j, hb, hj_lt)
      +hBj = mat_shape_drop_col(m, m, B, j, hb, hj_lt)
      +hABj = Mat.mat_shape_mul(m, m, m, A, mat_drop_col(B, j), ha, hBj)
      +hih_mul = mat_det_mul.aux(m, 2n, 0n, 0n, Nil{}, A, mat_drop_col(B, j), ha, hBj, B.ExIntro{m, {==}}, Unit{})
      +hminor = B.Q.eq_trans(
        mat_det_n(m, mat_drop_col(Mat.mat_mul(1n+m, A, B), j)),
        mat_det(Mat.mat_mul(m, A, mat_drop_col(B, j))),
        B.Q.mul(mat_det_n(m, A), mat_det_n(m, mat_drop_col(B, j))),
        B.Q.eq_trans(
          mat_det_n(m, mat_drop_col(Mat.mat_mul(1n+m, A, B), j)),
          mat_det_n(m, Mat.mat_mul(m, A, mat_drop_col(B, j))),
          mat_det(Mat.mat_mul(m, A, mat_drop_col(B, j))),
          mat_det_n_congr(m, mat_drop_col(Mat.mat_mul(1n+m, A, B), j), Mat.mat_mul(m, A, mat_drop_col(B, j)), hdrop),
          q_eq_of_eq(mat_det_n(m, Mat.mat_mul(m, A, mat_drop_col(B, j))), mat_det(Mat.mat_mul(m, A, mat_drop_col(B, j))),
            Equal.sym(B.Q, mat_det(Mat.mat_mul(m, A, mat_drop_col(B, j))),
              mat_det_n(m, Mat.mat_mul(m, A, mat_drop_col(B, j))),
              mat_det_eq_n(m, Mat.mat_mul(m, A, mat_drop_col(B, j)), hABj)))),
        B.Q.eq_trans(mat_det(Mat.mat_mul(m, A, mat_drop_col(B, j))),
          B.Q.mul(mat_det(A), mat_det(mat_drop_col(B, j))),
          B.Q.mul(mat_det_n(m, A), mat_det_n(m, mat_drop_col(B, j))),
          hih_mul,
          B.Q.mul_congr(mat_det(A), mat_det_n(m, A), mat_det(mat_drop_col(B, j)), mat_det_n(m, mat_drop_col(B, j)),
            q_eq_of_eq(mat_det(A), mat_det_n(m, A), mat_det_eq_n(m, A, ha)),
            q_eq_of_eq(mat_det(mat_drop_col(B, j)), mat_det_n(m, mat_drop_col(B, j)),
              mat_det_eq_n(m, mat_drop_col(B, j), hBj)))))
      +hhead = B.Q.eq_trans(
        B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r, j), mat_det_n(m, mat_drop_col(Mat.mat_mul(1n+m, A, B), j)))),
        B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r, j), B.Q.mul(mat_det_n(m, A), mat_det_n(m, mat_drop_col(B, j))))),
        B.Q.mul(mat_det_n(m, A), B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r, j), mat_det_n(m, mat_drop_col(B, j))))),
        B.Q.mul_congr_r(alt_sign(j),
          B.Q.mul(V.qvec_at(r, j), mat_det_n(m, mat_drop_col(Mat.mat_mul(1n+m, A, B), j))),
          B.Q.mul(V.qvec_at(r, j), B.Q.mul(mat_det_n(m, A), mat_det_n(m, mat_drop_col(B, j)))),
          B.Q.mul_congr_r(V.qvec_at(r, j), mat_det_n(m, mat_drop_col(Mat.mat_mul(1n+m, A, B), j)),
            B.Q.mul(mat_det_n(m, A), mat_det_n(m, mat_drop_col(B, j))), hminor)),
        R.Ring.q_eq(
          {Con{alt_sign(j), Con{V.qvec_at(r, j), Con{mat_det_n(m, A), Con{mat_det_n(m, mat_drop_col(B, j)), Nil{}}}}} : R.QEnv()},
          R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QMul{R.QV{2}, R.QV{3}}}},
          R.QMul{R.QV{2}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{3}}}},
          {==}))
      +htail = mat_det_mul.aux(1n+m, 0n, r1, 1n+j, r, A, B, ha, hb, nat_le_shift_succ(j, r1, 1n+m, hj), Unit{})
      B.Q.eq_trans(
        B.Q.add(
          B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r, j), mat_det_n(m, mat_drop_col(Mat.mat_mul(1n+m, A, B), j)))),
          mat_det_go(1n+m, r1, 1n+j, Con{r, Mat.mat_mul(1n+m, A, B)})),
        B.Q.add(
          B.Q.mul(mat_det_n(m, A), B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r, j), mat_det_n(m, mat_drop_col(B, j))))),
          B.Q.mul(mat_det_n(m, A), mat_det_go(1n+m, r1, 1n+j, Con{r, B}))),
        B.Q.mul(mat_det_n(m, A),
          B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r, j), mat_det_n(m, mat_drop_col(B, j)))),
            mat_det_go(1n+m, r1, 1n+j, Con{r, B}))),
        B.Q.add_congr(
          B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r, j), mat_det_n(m, mat_drop_col(Mat.mat_mul(1n+m, A, B), j)))),
          B.Q.mul(mat_det_n(m, A), B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r, j), mat_det_n(m, mat_drop_col(B, j))))),
          mat_det_go(1n+m, r1, 1n+j, Con{r, Mat.mat_mul(1n+m, A, B)}),
          B.Q.mul(mat_det_n(m, A), mat_det_go(1n+m, r1, 1n+j, Con{r, B})),
          hhead, htail),
        R.Ring.q_eq(
          {Con{mat_det_n(m, A),
            Con{B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(r, j), mat_det_n(m, mat_drop_col(B, j)))),
              Con{mat_det_go(1n+m, r1, 1n+j, Con{r, B}), Nil{}}}} : R.QEnv()},
          R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{0}, R.QV{2}}},
          R.QMul{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, {==}))
    case 1n+m 1n+0n _ MkMulStep{+A2, +a, +u, +Ap, +b0, +Bp, +hu, +hAp, +hb0, +hBp, +hB_eq, hdetA2, hmul_eq, hrel}:
      +hcons1 = mat_det_mul.aux(1n+m, 0n, 1n+m, 0n, b0, Ap, Bp, hAp, hBp, N.nat_le_refl(1n+m), Unit{})
      +hcons2 = mat_det_mul.aux(1n+m, 0n, 1n+m, 0n, V.qvec_lincomb(1n+m, u, Bp), Ap, Bp, hAp, hBp, N.nat_le_refl(1n+m), Unit{})
      mul_step_finish(m, A, A2, B, a, u, Ap, b0, Bp, hu, hAp, hb0, hBp, hB_eq, hdetA2, hmul_eq, hrel, hcons1, hcons2)
    case 1n+m 2n+0n _ _:
      mat_det_mul.aux(1n+m, 1n, 0n, 0n, Nil{}, A, B, ha, hb, B.ExIntro{1n+m, {==}}, mul_step_build(m, A, B, ha, hb))
    case 1n+m 3n+m3 _ _:
      mat_det_mul.aux(1n+m, 2n+m3, 0n, 0n, Nil{}, A, B, ha, hb, B.ExIntro{1n+m, {==}}, Unit{})

def mat_det_mul(+n: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: Mat.mat_shape(n, n, A), +hb: Mat.mat_shape(n, n, B)) ->
  B.Q.eq(mat_det(Mat.mat_mul(n, A, B)), B.Q.mul(mat_det(A), mat_det(B))):
  mat_det_mul.aux(n, 2n, 0n, 0n, Nil{}, A, B, ha, hb, B.ExIntro{n, {==}}, Unit{})

# --- Transpose invariance: `det(A^T) = det(A)` ---

def mat_det_go_row0_zero_tail(+m: Nat, +rem: Nat, +j: Nat, +M: V.QMat(),
  +hz: V.AllZero(V.qvec_tail(mat_row(M, 0n)))) ->
  B.Q.eq(mat_det_go(1n+m, rem, 1n+j, M), B.Q.zero()):
  match rem:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+r1:
      +ha0 = B.Q.eq_trans(Mat.mat_at(M, 0n, 1n+j), V.qvec_at(V.qvec_tail(mat_row(M, 0n)), j), B.Q.zero(),
        q_eq_of_eq(Mat.mat_at(M, 0n, 1n+j), V.qvec_at(V.qvec_tail(mat_row(M, 0n)), j),
          Equal.trans(B.Q, Mat.mat_at(M, 0n, 1n+j), V.qvec_at(mat_row(M, 0n), 1n+j),
            V.qvec_at(V.qvec_tail(mat_row(M, 0n)), j),
            mat_at_eq_row_at(M, 0n, 1n+j),
            Equal.sym(B.Q, V.qvec_at(V.qvec_tail(mat_row(M, 0n)), j), V.qvec_at(mat_row(M, 0n), 1n+j),
              Mat.qvec_at_tail(mat_row(M, 0n), j)))),
        qvec_at_all_zero(V.qvec_tail(mat_row(M, 0n)), hz, j))
      +d = mat_det_n(m, mat_minor(M, 0n, 1n+j))
      +hterm0 = B.Q.eq_trans(
        B.Q.mul(alt_sign(1n+j), B.Q.mul(Mat.mat_at(M, 0n, 1n+j), d)),
        B.Q.mul(alt_sign(1n+j), B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(alt_sign(1n+j), B.Q.mul(Mat.mat_at(M, 0n, 1n+j), d), B.Q.zero(),
          B.Q.eq_trans(B.Q.mul(Mat.mat_at(M, 0n, 1n+j), d), B.Q.mul(B.Q.zero(), d), B.Q.zero(),
            B.Q.mul_congr(Mat.mat_at(M, 0n, 1n+j), B.Q.zero(), d, d, ha0, B.Q.eq_refl(d)), B.Q.mul_zero_l(d))),
        B.Q.mul_zero_r(alt_sign(1n+j)))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(alt_sign(1n+j), B.Q.mul(Mat.mat_at(M, 0n, 1n+j), d)), mat_det_go(1n+m, r1, 2n+j, M)),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(alt_sign(1n+j), B.Q.mul(Mat.mat_at(M, 0n, 1n+j), d)), B.Q.zero(),
          mat_det_go(1n+m, r1, 2n+j, M), B.Q.zero(),
          hterm0, mat_det_go_row0_zero_tail(m, r1, 1n+j, M, hz)),
        B.Q.add_zero_r(B.Q.zero()))

def mat_det_n_row0_zero_tail(+m: Nat, +M: V.QMat(),
  +hz: V.AllZero(V.qvec_tail(mat_row(M, 0n)))) ->
  B.Q.eq(mat_det_n(1n+m, M), B.Q.mul(Mat.mat_at(M, 0n, 0n), mat_det_n(m, mat_minor(M, 0n, 0n)))):
  B.Q.eq_trans(
    B.Q.add(B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(M, 0n, 0n), mat_det_n(m, mat_minor(M, 0n, 0n)))),
      mat_det_go(1n+m, m, 1n, M)),
    B.Q.add(B.Q.mul(Mat.mat_at(M, 0n, 0n), mat_det_n(m, mat_minor(M, 0n, 0n))), B.Q.zero()),
    B.Q.mul(Mat.mat_at(M, 0n, 0n), mat_det_n(m, mat_minor(M, 0n, 0n))),
    B.Q.add_congr(
      B.Q.mul(B.Q.one(), B.Q.mul(Mat.mat_at(M, 0n, 0n), mat_det_n(m, mat_minor(M, 0n, 0n)))),
      B.Q.mul(Mat.mat_at(M, 0n, 0n), mat_det_n(m, mat_minor(M, 0n, 0n))),
      mat_det_go(1n+m, m, 1n, M), B.Q.zero(),
      B.Q.mul_one_l(B.Q.mul(Mat.mat_at(M, 0n, 0n), mat_det_n(m, mat_minor(M, 0n, 0n)))),
      mat_det_go_row0_zero_tail(m, m, 0n, M, hz)),
    B.Q.add_zero_r(B.Q.mul(Mat.mat_at(M, 0n, 0n), mat_det_n(m, mat_minor(M, 0n, 0n)))))

def mat_row0_transpose_eq_col0(+m: Nat, +A: V.QMat()) ->
  {mat_row(Mat.mat_transpose(1n+m, A), 0n) == V.mat_col0(A) : V.QVec()}:
  {==}

def mat_det_transpose_from_below(+m: Nat, +A2: V.QMat(), +hA2: Mat.mat_shape(1n+m, 1n+m, A2),
  +hbelow: V.AllZero(V.mat_col0(mat_drop_row(A2, 0n))),
  hmin_ih: B.Q.eq(mat_det(Mat.mat_transpose(m, mat_minor(A2, 0n, 0n))), mat_det(mat_minor(A2, 0n, 0n)))) ->
  B.Q.eq(mat_det(Mat.mat_transpose(1n+m, A2)), mat_det(A2)):
  +A2t = Mat.mat_transpose(1n+m, A2)
  +hA2t = Mat.mat_shape_transpose(1n+m, 1n+m, A2, hA2)
  +hz_tail = V.all_zero_rew(V.mat_col0(mat_drop_row(A2, 0n)), V.qvec_tail(mat_row(A2t, 0n)),
    Equal.trans(V.QVec(), V.mat_col0(mat_drop_row(A2, 0n)), V.qvec_tail(V.mat_col0(A2)), V.qvec_tail(mat_row(A2t, 0n)),
      mat_col0_drop_row0(A2),
      Equal.cong(V.QVec(), V.QVec(), t => V.qvec_tail(t), V.mat_col0(A2), mat_row(A2t, 0n),
        Equal.sym(V.QVec(), mat_row(A2t, 0n), V.mat_col0(A2), mat_row0_transpose_eq_col0(m, A2)))),
    hbelow)
  +hmin_s = mat_shape_minor(m, m, A2, 0n, 0n, hA2, nat_lt_zero_succ(m), nat_lt_zero_succ(m))
  +hmin_t_s = Mat.mat_shape_transpose(m, m, mat_minor(A2, 0n, 0n), hmin_s)
  +hmin_det = B.Q.eq_trans(
    mat_det_n(m, mat_minor(A2t, 0n, 0n)),
    mat_det(Mat.mat_transpose(m, mat_minor(A2, 0n, 0n))),
    mat_det_n(m, mat_minor(A2, 0n, 0n)),
    B.Q.eq_trans(mat_det_n(m, mat_minor(A2t, 0n, 0n)),
      mat_det_n(m, Mat.mat_transpose(m, mat_minor(A2, 0n, 0n))),
      mat_det(Mat.mat_transpose(m, mat_minor(A2, 0n, 0n))),
      mat_det_n_congr(m, mat_minor(A2t, 0n, 0n), Mat.mat_transpose(m, mat_minor(A2, 0n, 0n)),
        mat_minor_transpose(m, m, A2, hA2, 0n, 0n, nat_lt_zero_succ(m), nat_lt_zero_succ(m))),
      q_eq_of_eq(mat_det_n(m, Mat.mat_transpose(m, mat_minor(A2, 0n, 0n))),
        mat_det(Mat.mat_transpose(m, mat_minor(A2, 0n, 0n))),
        Equal.sym(B.Q, mat_det(Mat.mat_transpose(m, mat_minor(A2, 0n, 0n))),
          mat_det_n(m, Mat.mat_transpose(m, mat_minor(A2, 0n, 0n))),
          mat_det_eq_n(m, Mat.mat_transpose(m, mat_minor(A2, 0n, 0n)), hmin_t_s)))),
    B.Q.eq_trans(mat_det(Mat.mat_transpose(m, mat_minor(A2, 0n, 0n))),
      mat_det(mat_minor(A2, 0n, 0n)), mat_det_n(m, mat_minor(A2, 0n, 0n)),
      hmin_ih,
      q_eq_of_eq(mat_det(mat_minor(A2, 0n, 0n)), mat_det_n(m, mat_minor(A2, 0n, 0n)),
        mat_det_eq_n(m, mat_minor(A2, 0n, 0n), hmin_s))))
  +h00 = q_eq_of_eq(Mat.mat_at(A2t, 0n, 0n), Mat.mat_at(A2, 0n, 0n),
    Mat.mat_at_transpose(1n+m, A2, mat_shape_all_len(1n+m, 1n+m, A2, hA2), 0n, 0n))
  B.Q.eq_trans(mat_det(A2t),
    B.Q.mul(Mat.mat_at(A2, 0n, 0n), mat_det_n(m, mat_minor(A2, 0n, 0n))), mat_det(A2),
    B.Q.eq_trans(mat_det(A2t), mat_det_n(1n+m, A2t),
      B.Q.mul(Mat.mat_at(A2, 0n, 0n), mat_det_n(m, mat_minor(A2, 0n, 0n))),
      q_eq_of_eq(mat_det(A2t), mat_det_n(1n+m, A2t), mat_det_eq_n(1n+m, A2t, hA2t)),
      B.Q.eq_trans(mat_det_n(1n+m, A2t),
        B.Q.mul(Mat.mat_at(A2t, 0n, 0n), mat_det_n(m, mat_minor(A2t, 0n, 0n))),
        B.Q.mul(Mat.mat_at(A2, 0n, 0n), mat_det_n(m, mat_minor(A2, 0n, 0n))),
        mat_det_n_row0_zero_tail(m, A2t, hz_tail),
        B.Q.mul_congr(Mat.mat_at(A2t, 0n, 0n), Mat.mat_at(A2, 0n, 0n),
          mat_det_n(m, mat_minor(A2t, 0n, 0n)), mat_det_n(m, mat_minor(A2, 0n, 0n)), h00, hmin_det))),
    B.Q.eq_trans(B.Q.mul(Mat.mat_at(A2, 0n, 0n), mat_det_n(m, mat_minor(A2, 0n, 0n))),
      mat_det_n(1n+m, A2), mat_det(A2),
      B.Q.eq_sym(mat_det_n(1n+m, A2), B.Q.mul(Mat.mat_at(A2, 0n, 0n), mat_det_n(m, mat_minor(A2, 0n, 0n))),
        mat_det_n_col0_zero_below(m, A2, hbelow)),
      q_eq_of_eq(mat_det_n(1n+m, A2), mat_det(A2),
        Equal.sym(B.Q, mat_det(A2), mat_det_n(1n+m, A2), mat_det_eq_n(1n+m, A2, hA2)))))

def mat_det_transpose_elim_bridge(+m: Nat, +cs: V.QVec(), +A1: V.QMat(),
  +hcs: {V.qvec_len(cs) == m : Nat}, +hA1: Mat.mat_shape(1n+m, 1n+m, A1),
  hA2_tr: B.Q.eq(mat_det(Mat.mat_transpose(1n+m, Mat.mat_mul(1n+m, mat_elim_lower(m, cs), A1))),
                 mat_det(Mat.mat_mul(1n+m, mat_elim_lower(m, cs), A1)))) ->
  B.Q.eq(mat_det(Mat.mat_transpose(1n+m, A1)), mat_det(A1)):
  +L = mat_elim_lower(m, cs)
  +hL = mat_shape_elim_lower(m, cs, hcs)
  +A2 = Mat.mat_mul(1n+m, L, A1)
  +hA1t = Mat.mat_shape_transpose(1n+m, 1n+m, A1, hA1)
  +hLt = Mat.mat_shape_transpose(1n+m, 1n+m, L, hL)
  +hA2t_eq = mat_mul_transpose(1n+m, 1n+m, 1n+m, L, A1, hL, hA1)
  +hA2t_det = B.Q.eq_trans(mat_det(Mat.mat_transpose(1n+m, A2)),
    mat_det(Mat.mat_mul(1n+m, Mat.mat_transpose(1n+m, A1), Mat.mat_transpose(1n+m, L))),
    mat_det(Mat.mat_transpose(1n+m, A1)),
    mat_det_congr(Mat.mat_transpose(1n+m, A2),
      Mat.mat_mul(1n+m, Mat.mat_transpose(1n+m, A1), Mat.mat_transpose(1n+m, L)), hA2t_eq),
    B.Q.eq_trans(mat_det(Mat.mat_mul(1n+m, Mat.mat_transpose(1n+m, A1), Mat.mat_transpose(1n+m, L))),
      B.Q.mul(mat_det(Mat.mat_transpose(1n+m, A1)), mat_det(Mat.mat_transpose(1n+m, L))),
      mat_det(Mat.mat_transpose(1n+m, A1)),
      mat_det_mul(1n+m, Mat.mat_transpose(1n+m, A1), Mat.mat_transpose(1n+m, L), hA1t, hLt),
      B.Q.eq_trans(B.Q.mul(mat_det(Mat.mat_transpose(1n+m, A1)), mat_det(Mat.mat_transpose(1n+m, L))),
        B.Q.mul(mat_det(Mat.mat_transpose(1n+m, A1)), B.Q.one()), mat_det(Mat.mat_transpose(1n+m, A1)),
        B.Q.mul_congr_r(mat_det(Mat.mat_transpose(1n+m, A1)), mat_det(Mat.mat_transpose(1n+m, L)), B.Q.one(),
          mat_det_elim_lower_transpose(m, cs, hcs)),
        B.Q.mul_one_r(mat_det(Mat.mat_transpose(1n+m, A1))))))
  B.Q.eq_trans(mat_det(Mat.mat_transpose(1n+m, A1)), mat_det(Mat.mat_transpose(1n+m, A2)), mat_det(A1),
    B.Q.eq_sym(mat_det(Mat.mat_transpose(1n+m, A2)), mat_det(Mat.mat_transpose(1n+m, A1)), hA2t_det),
    B.Q.eq_trans(mat_det(Mat.mat_transpose(1n+m, A2)), mat_det(A2), mat_det(A1),
      hA2_tr, mat_det_elim_lower_mul(m, cs, A1, hcs, hA1)))

def tr_arg_ty(+mode: Nat, +n: Nat, +A: V.QMat()) -> Data:
  match mode n:
    case 0n 1n+m: PivotReduced<m, A>
    case _ _: Unit

def mat_det_transpose.aux(+n: Nat, +mode: Nat, +A: V.QMat(), +ha: Mat.mat_shape(n, n, A),
  pr: tr_arg_ty(mode, n, A)) -> B.Q.eq(mat_det(Mat.mat_transpose(n, A)), mat_det(A)):
  match n mode pr:
    case 0n _ _:
      B.Q.eq_trans(mat_det(Nil{}), B.Q.one(), mat_det(A), B.Q.eq_refl(B.Q.one()),
        B.Q.eq_sym(mat_det(A), B.Q.one(), q_eq_of_eq(mat_det(A), B.Q.one(), mat_det_eq_n(0n, A, ha))))
    case 1n+m 1n+0n _:
      mat_det_transpose.aux(1n+m, 0n, A, ha, pivot_reduce(m, A, ha))
    case 1n+m 2n+m2 _:
      mat_det_transpose.aux(1n+m, 1n+m2, A, ha, Unit{})
    case 1n+m 0n PRZeroCol0{+hz}:
      +At = Mat.mat_transpose(1n+m, A)
      +hAt = Mat.mat_shape_transpose(1n+m, 1n+m, A, ha)
      +hAt0 = mat_det_zero_row(1n+m, At, 0n, hAt, nat_lt_zero_succ(m),
        V.all_zero_rew(V.mat_col0(A), mat_row(At, 0n),
          Equal.sym(V.QVec(), mat_row(At, 0n), V.mat_col0(A), mat_row0_transpose_eq_col0(m, A)), hz))
      +hA0 = B.Q.eq_trans(mat_det(A), mat_det_n(1n+m, A), B.Q.zero(),
        q_eq_of_eq(mat_det(A), mat_det_n(1n+m, A), mat_det_eq_n(1n+m, A, ha)),
        mat_det_n_zero_col0(m, A, hz))
      B.Q.eq_trans(mat_det(At), B.Q.zero(), mat_det(A), hAt0, B.Q.eq_sym(mat_det(A), B.Q.zero(), hA0))
    case 1n+m 0n PRElimNoSwap{+cs, +hcs, +hbelow}:
      +A2 = Mat.mat_mul(1n+m, mat_elim_lower(m, cs), A)
      +hA2 = Mat.mat_shape_mul(1n+m, 1n+m, 1n+m, mat_elim_lower(m, cs), A, mat_shape_elim_lower(m, cs, hcs), ha)
      +hmin_s = mat_shape_minor(m, m, A2, 0n, 0n, hA2, nat_lt_zero_succ(m), nat_lt_zero_succ(m))
      +hih = mat_det_transpose.aux(m, 1n, mat_minor(A2, 0n, 0n), hmin_s, Unit{})
      mat_det_transpose_elim_bridge(m, cs, A, hcs, ha, mat_det_transpose_from_below(m, A2, hA2, hbelow, hih))
    case 1n+m 0n PRElimSwap{+p1, +hp, +cs, +hcs, +hbelow}:
      +S = mat_swap_mat(1n+m, 0n, 1n+p1)
      +hS = mat_shape_swap_mat(1n+m, 0n, 1n+p1, nat_lt_zero_succ(m), hp)
      +hne = {B.OrL{nat_lt_zero_succ(p1)} : NatNe(0n, 1n+p1)}
      +A1 = mat_swap_rows(A, 0n, 1n+p1)
      +hA1 = mat_shape_swap_rows(1n+m, 1n+m, A, 0n, 1n+p1, ha, nat_lt_zero_succ(m), hp)
      +A2 = Mat.mat_mul(1n+m, mat_elim_lower(m, cs), A1)
      +hA2 = Mat.mat_shape_mul(1n+m, 1n+m, 1n+m, mat_elim_lower(m, cs), A1, mat_shape_elim_lower(m, cs, hcs), hA1)
      +hmin_s = mat_shape_minor(m, m, A2, 0n, 0n, hA2, nat_lt_zero_succ(m), nat_lt_zero_succ(m))
      +hih = mat_det_transpose.aux(m, 1n, mat_minor(A2, 0n, 0n), hmin_s, Unit{})
      +hA1_tr = mat_det_transpose_elim_bridge(m, cs, A1, hcs, hA1, mat_det_transpose_from_below(m, A2, hA2, hbelow, hih))
      +hA1t_eq = Mat.mat_eq_trans(
        Mat.mat_transpose(1n+m, A1),
        Mat.mat_transpose(1n+m, Mat.mat_mul(1n+m, S, A)),
        Mat.mat_mul(1n+m, Mat.mat_transpose(1n+m, A), S),
        mat_transpose_congr(1n+m, 1n+m, A1, Mat.mat_mul(1n+m, S, A), hA1,
          Mat.mat_shape_mul(1n+m, 1n+m, 1n+m, S, A, hS, ha),
          Mat.mat_eq_sym(Mat.mat_mul(1n+m, S, A), A1, mat_swap_mat_mul(1n+m, 1n+m, A, 0n, 1n+p1, ha, nat_lt_zero_succ(m), hp, hne))),
        Mat.mat_eq_trans(
          Mat.mat_transpose(1n+m, Mat.mat_mul(1n+m, S, A)),
          Mat.mat_mul(1n+m, Mat.mat_transpose(1n+m, A), Mat.mat_transpose(1n+m, S)),
          Mat.mat_mul(1n+m, Mat.mat_transpose(1n+m, A), S),
          mat_mul_transpose(1n+m, 1n+m, 1n+m, S, A, hS, ha),
          mat_mul_congr(1n+m, 1n+m, Mat.mat_transpose(1n+m, A), Mat.mat_transpose(1n+m, A),
            Mat.mat_transpose(1n+m, S), S, Mat.mat_shape_transpose(1n+m, 1n+m, S, hS), hS,
            Mat.mat_eq_refl(Mat.mat_transpose(1n+m, A)),
            mat_transpose_swap_mat(1n+m, 0n, 1n+p1, nat_lt_zero_succ(m), hp, hne))))
      +hA1t_neg = B.Q.eq_trans(mat_det(Mat.mat_transpose(1n+m, A1)),
        B.Q.mul(mat_det(Mat.mat_transpose(1n+m, A)), mat_det(S)),
        B.Q.neg(mat_det(Mat.mat_transpose(1n+m, A))),
        B.Q.eq_trans(mat_det(Mat.mat_transpose(1n+m, A1)),
          mat_det(Mat.mat_mul(1n+m, Mat.mat_transpose(1n+m, A), S)),
          B.Q.mul(mat_det(Mat.mat_transpose(1n+m, A)), mat_det(S)),
          mat_det_congr(Mat.mat_transpose(1n+m, A1), Mat.mat_mul(1n+m, Mat.mat_transpose(1n+m, A), S), hA1t_eq),
          mat_det_mul(1n+m, Mat.mat_transpose(1n+m, A), S, Mat.mat_shape_transpose(1n+m, 1n+m, A, ha), hS)),
        B.Q.eq_trans(B.Q.mul(mat_det(Mat.mat_transpose(1n+m, A)), mat_det(S)),
          B.Q.mul(mat_det(Mat.mat_transpose(1n+m, A)), B.Q.neg_one()),
          B.Q.neg(mat_det(Mat.mat_transpose(1n+m, A))),
          B.Q.mul_congr_r(mat_det(Mat.mat_transpose(1n+m, A)), mat_det(S), B.Q.neg_one(),
            mat_det_swap_mat(1n+m, 0n, 1n+p1, nat_lt_zero_succ(m), hp, he => N.nat_zero_ne_succ(p1, he))),
          R.Ring.q_eq({Con{mat_det(Mat.mat_transpose(1n+m, A)), Nil{}} : R.QEnv()},
            R.QMul{R.QV{0}, R.QC{B.Q.neg_one()}}, R.QNeg{R.QV{0}}, {==})))
      +hA1_neg = mat_det_swap_rows(1n+m, A, 0n, 1n+p1, ha, nat_lt_zero_succ(m), hp, he => N.nat_zero_ne_succ(p1, he))
      q_eq_of_neg_eq(mat_det(Mat.mat_transpose(1n+m, A)), mat_det(A),
        B.Q.eq_trans(B.Q.neg(mat_det(Mat.mat_transpose(1n+m, A))), mat_det(Mat.mat_transpose(1n+m, A1)),
          B.Q.neg(mat_det(A)),
          B.Q.eq_sym(mat_det(Mat.mat_transpose(1n+m, A1)), B.Q.neg(mat_det(Mat.mat_transpose(1n+m, A))), hA1t_neg),
          B.Q.eq_trans(mat_det(Mat.mat_transpose(1n+m, A1)), mat_det(A1), B.Q.neg(mat_det(A)), hA1_tr, hA1_neg)))

def mat_det_transpose(+n: Nat, +A: V.QMat(), +ha: Mat.mat_shape(n, n, A)) ->
  B.Q.eq(mat_det(Mat.mat_transpose(n, A)), mat_det(A)):
  mat_det_transpose.aux(n, 1n, A, ha, Unit{})


# ============================================================================
# Section 4: Classical Adjugate & Denominator-Free Ribet-Cramer Cancellation
# ============================================================================

def mat_cofactor_n(+n: Nat, +A: V.QMat(), +i: Nat, +j: Nat) -> B.Q:
  match n:
    case 0n: B.Q.zero()
    case 1n+m: B.Q.mul(alt_sign(Nat.add(i, j)), mat_det_n(m, mat_minor(A, i, j)))

def mat_adj_row(+n: Nat, +A: V.QMat(), +i: Nat, +rem: Nat, +j: Nat) -> V.QVec():
  match rem:
    case 0n: Nil{}
    case 1n+r1: Con{mat_cofactor_n(n, A, j, i), mat_adj_row(n, A, i, r1, 1n+j)}

def mat_adj_rows(+n: Nat, +A: V.QMat(), +rem: Nat, +i: Nat) -> V.QMat():
  match rem:
    case 0n: Nil{}
    case 1n+r1: Con{mat_adj_row(n, A, i, n, 0n), mat_adj_rows(n, A, r1, 1n+i)}

def mat_adj_n(+n: Nat, +A: V.QMat()) -> V.QMat():
  mat_adj_rows(n, A, n, 0n)

def mat_adj(+A: V.QMat()) -> V.QMat():
  mat_adj_n(mat_rows(A), A)

def mat_adj_row_len(+n: Nat, +A: V.QMat(), +i: Nat, +rem: Nat, +j: Nat) ->
  {V.qvec_len(mat_adj_row(n, A, i, rem, j)) == rem : Nat}:
  match rem:
    case 0n: {==}
    case 1n+r1:
      Equal.cong(Nat, Nat, t => 1n+t, V.qvec_len(mat_adj_row(n, A, i, r1, 1n+j)), r1,
        mat_adj_row_len(n, A, i, r1, 1n+j))

def mat_adj_rows_shape(+n: Nat, +A: V.QMat(), +rem: Nat, +i: Nat) ->
  Mat.mat_shape(rem, n, mat_adj_rows(n, A, rem, i)):
  match rem:
    case 0n: B.AndIntro{{==}, Unit{}}
    case 1n+r1:
      +ih = mat_adj_rows_shape(n, A, r1, 1n+i)
      B.AndIntro{
        Equal.cong(Nat, Nat, t => 1n+t, mat_rows(mat_adj_rows(n, A, r1, 1n+i)), r1,
          mat_shape_rows(r1, n, mat_adj_rows(n, A, r1, 1n+i), ih)),
        B.AndIntro{mat_adj_row_len(n, A, i, n, 0n),
          mat_shape_all_len(r1, n, mat_adj_rows(n, A, r1, 1n+i), ih)}}

def mat_shape_adj_n(+n: Nat, +A: V.QMat()) -> Mat.mat_shape(n, n, mat_adj_n(n, A)):
  mat_adj_rows_shape(n, A, n, 0n)

def mat_adj_eq_n(+n: Nat, +A: V.QMat(), ha: Mat.mat_shape(n, n, A)) ->
  {mat_adj(A) == mat_adj_n(n, A) : V.QMat()}:
  Equal.cong(Nat, V.QMat(), t => mat_adj_n(t, A), mat_rows(A), n, mat_shape_rows(n, n, A, ha))

def mat_shape_rew(+r: Nat, +c: Nat, +M1: V.QMat(), +M2: V.QMat(),
  h: {M1 == M2 : V.QMat()}, hm: Mat.mat_shape(r, c, M1)) -> Mat.mat_shape(r, c, M2):
  %h : Mat.mat_shape(r, c, _)
  hm

def mat_shape_adj(+n: Nat, +A: V.QMat(), ha: Mat.mat_shape(n, n, A)) ->
  Mat.mat_shape(n, n, mat_adj(A)):
  mat_shape_rew(n, n, mat_adj_n(n, A), mat_adj(A),
    Equal.sym(V.QMat(), mat_adj(A), mat_adj_n(n, A), mat_adj_eq_n(n, A, ha)),
    mat_shape_adj_n(n, A))

def qvec_at_adj_row(+n: Nat, +A: V.QMat(), +i: Nat, +rem: Nat, +j: Nat, +d: Nat,
  hd: N.NatLt(d, rem)) ->
  {V.qvec_at(mat_adj_row(n, A, i, rem, j), d) == mat_cofactor_n(n, A, Nat.add(j, d), i) : B.Q}:
  match rem d hd:
    case 0n _ h0:
      B.Empty.elim({V.qvec_at(Nil{}, d) == mat_cofactor_n(n, A, Nat.add(j, d), i) : B.Q}, nat_lt_zero(d, h0))
    case 1n+_ 0n _:
      Equal.cong(Nat, B.Q, t => mat_cofactor_n(n, A, t, i), j, Nat.add(j, 0n),
        Equal.sym(Nat, Nat.add(j, 0n), j, N.nat_add_zero_r(j)))
    case 1n+r1 1n+d1 hd1:
      Equal.trans(B.Q,
        V.qvec_at(mat_adj_row(n, A, i, r1, 1n+j), d1),
        mat_cofactor_n(n, A, 1n+Nat.add(j, d1), i),
        mat_cofactor_n(n, A, Nat.add(j, 1n+d1), i),
        qvec_at_adj_row(n, A, i, r1, 1n+j, d1, V.nat_lt_succ_inj(d1, r1, hd1)),
        Equal.cong(Nat, B.Q, t => mat_cofactor_n(n, A, t, i), 1n+Nat.add(j, d1), Nat.add(j, 1n+d1),
          Equal.sym(Nat, Nat.add(j, 1n+d1), 1n+Nat.add(j, d1), N.nat_add_succ_r(j, d1))))

def mat_row_adj_rows(+n: Nat, +A: V.QMat(), +rem: Nat, +i: Nat, +d: Nat,
  hd: N.NatLt(d, rem)) ->
  {mat_row(mat_adj_rows(n, A, rem, i), d) == mat_adj_row(n, A, Nat.add(i, d), n, 0n) : V.QVec()}:
  match rem d hd:
    case 0n _ h0:
      B.Empty.elim({Nil{} == mat_adj_row(n, A, Nat.add(i, d), n, 0n) : V.QVec()}, nat_lt_zero(d, h0))
    case 1n+_ 0n _:
      Equal.cong(Nat, V.QVec(), t => mat_adj_row(n, A, t, n, 0n), i, Nat.add(i, 0n),
        Equal.sym(Nat, Nat.add(i, 0n), i, N.nat_add_zero_r(i)))
    case 1n+r1 1n+d1 hd1:
      Equal.trans(V.QVec(),
        mat_row(mat_adj_rows(n, A, r1, 1n+i), d1),
        mat_adj_row(n, A, 1n+Nat.add(i, d1), n, 0n),
        mat_adj_row(n, A, Nat.add(i, 1n+d1), n, 0n),
        mat_row_adj_rows(n, A, r1, 1n+i, d1, V.nat_lt_succ_inj(d1, r1, hd1)),
        Equal.cong(Nat, V.QVec(), t => mat_adj_row(n, A, t, n, 0n), 1n+Nat.add(i, d1), Nat.add(i, 1n+d1),
          Equal.sym(Nat, Nat.add(i, 1n+d1), 1n+Nat.add(i, d1), N.nat_add_succ_r(i, d1))))

def mat_at_adj_n(+n: Nat, +A: V.QMat(), +i: Nat, +j: Nat,
  hi: N.NatLt(i, n), hj: N.NatLt(j, n)) ->
  {Mat.mat_at(mat_adj_n(n, A), i, j) == mat_cofactor_n(n, A, j, i) : B.Q}:
  Equal.trans(B.Q,
    Mat.mat_at(mat_adj_n(n, A), i, j),
    V.qvec_at(mat_adj_row(n, A, i, n, 0n), j),
    mat_cofactor_n(n, A, j, i),
    Equal.trans(B.Q,
      Mat.mat_at(mat_adj_n(n, A), i, j),
      V.qvec_at(mat_row(mat_adj_n(n, A), i), j),
      V.qvec_at(mat_adj_row(n, A, i, n, 0n), j),
      mat_at_eq_row_at(mat_adj_n(n, A), i, j),
      Equal.cong(V.QVec(), B.Q, t => V.qvec_at(t, j), mat_row(mat_adj_n(n, A), i),
        mat_adj_row(n, A, i, n, 0n), mat_row_adj_rows(n, A, n, 0n, i, hi))),
    qvec_at_adj_row(n, A, i, n, 0n, j, hj))

def mat_at_adj(+n: Nat, +A: V.QMat(), +i: Nat, +j: Nat,
  ha: Mat.mat_shape(n, n, A), hi: N.NatLt(i, n), hj: N.NatLt(j, n)) ->
  {Mat.mat_at(mat_adj(A), i, j) == mat_cofactor_n(n, A, j, i) : B.Q}:
  Equal.trans(B.Q, Mat.mat_at(mat_adj(A), i, j), Mat.mat_at(mat_adj_n(n, A), i, j), mat_cofactor_n(n, A, j, i),
    Equal.cong(V.QMat(), B.Q, t => Mat.mat_at(t, i, j), mat_adj(A), mat_adj_n(n, A), mat_adj_eq_n(n, A, ha)),
    mat_at_adj_n(n, A, i, j, hi, hj))

# --- Moving row `k` to top and Laplace expansion along arbitrary row `k` ---

def mat_drop_row_swap_adj.go(+r: Nat, +k: Nat, +M: V.QMat(),
  hm: {mat_rows(M) == r : Nat}, hk: N.NatLt(1n+k, r)) ->
  {mat_drop_row(mat_swap_adj.go(k, M), k) == mat_drop_row(M, 1n+k) : V.QMat()}:
  match r k M hm hk:
    case 0n _ _ _ h0:
      B.Empty.elim({mat_drop_row(mat_swap_adj.go(k, M), k) == mat_drop_row(M, 1n+k) : V.QMat()}, nat_lt_zero(1n+k, h0))
    case 1n+r1 0n Nil{} h0 _:
      B.Empty.elim({Nil{} == Nil{} : V.QMat()}, N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 0n Con{+a, Nil{}} h1 hk0:
      B.Empty.elim({Nil{} == Con{a, Nil{}} : V.QMat()},
        nat_lt_zero(0n, N.nat_lt_rew_r(0n, r1, 0n, Equal.sym(Nat, 0n, r1, N.nat_succ_inj(0n, r1, h1)), V.nat_lt_succ_inj(0n, r1, hk0))))
    case 1n+_ 0n Con{_, Con{_, _}} _ _: {==}
    case 1n+r1 1n+k1 Nil{} h0 _:
      B.Empty.elim({Nil{} == Nil{} : V.QMat()}, N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 1n+k1 Con{+a, +rest} h1 hk1:
      Equal.cong(V.QMat(), V.QMat(), t => Con{a, t},
        mat_drop_row(mat_swap_adj.go(k1, rest), k1), mat_drop_row(rest, 1n+k1),
        mat_drop_row_swap_adj.go(r1, k1, rest, N.nat_succ_inj(mat_rows(rest), r1, h1), V.nat_lt_succ_inj(1n+k1, r1, hk1)))

def mat_drop_row_swap_adj(+r: Nat, +M: V.QMat(), +k: Nat,
  hm: {mat_rows(M) == r : Nat}, hk: N.NatLt(1n+k, r)) ->
  {mat_drop_row(mat_swap_adj(M, k), k) == mat_drop_row(M, 1n+k) : V.QMat()}:
  mat_drop_row_swap_adj.go(r, k, M, hm, hk)

def mat_cons_row0_drop0(+m: Nat, +M: V.QMat(), hm: {mat_rows(M) == 1n+m : Nat}) ->
  {Con{mat_row(M, 0n), mat_drop_row(M, 0n)} == M : V.QMat()}:
  match M hm:
    case Nil{} h0: B.Empty.elim({Con{Nil{}, Nil{}} == Nil{} : V.QMat()}, N.nat_zero_ne_succ(m, h0))
    case Con{_, _} _: {==}

def mat_det_move_row_top(+m: Nat, +k: Nat, +M: V.QMat(),
  +hm: {mat_rows(M) == 1n+m : Nat}, +hk: N.NatLt(k, 1n+m)) ->
  B.Q.eq(mat_det_n(1n+m, Con{mat_row(M, k), mat_drop_row(M, k)}), B.Q.mul(alt_sign(k), mat_det_n(1n+m, M))):
  match k hk:
    case 0n _:
      B.Q.eq_trans(mat_det_n(1n+m, Con{mat_row(M, 0n), mat_drop_row(M, 0n)}), mat_det_n(1n+m, M),
        B.Q.mul(B.Q.one(), mat_det_n(1n+m, M)),
        q_eq_of_eq(mat_det_n(1n+m, Con{mat_row(M, 0n), mat_drop_row(M, 0n)}), mat_det_n(1n+m, M),
          Equal.cong(V.QMat(), B.Q, t => mat_det_n(1n+m, t), Con{mat_row(M, 0n), mat_drop_row(M, 0n)}, M,
            mat_cons_row0_drop0(m, M, hm))),
        B.Q.eq_sym(B.Q.mul(B.Q.one(), mat_det_n(1n+m, M)), mat_det_n(1n+m, M), B.Q.mul_one_l(mat_det_n(1n+m, M))))
    case 1n+k1 +hk1:
      +M1 = mat_swap_adj(M, k1)
      +hm1 = Equal.trans(Nat, mat_rows(M1), mat_rows(M), 1n+m, mat_swap_adj_rows(M, k1), hm)
      +hrow = mat_row_swap_adj_i(1n+m, M, k1, hm, hk1)
      +hdrop = mat_drop_row_swap_adj(1n+m, M, k1, hm, hk1)
      +hmove_eq = Equal.trans(V.QMat(),
        Con{mat_row(M, 1n+k1), mat_drop_row(M, 1n+k1)},
        Con{mat_row(M1, k1), mat_drop_row(M, 1n+k1)},
        Con{mat_row(M1, k1), mat_drop_row(M1, k1)},
        Equal.cong(V.QVec(), V.QMat(), t => Con{t, mat_drop_row(M, 1n+k1)},
          mat_row(M, 1n+k1), mat_row(M1, k1),
          Equal.sym(V.QVec(), mat_row(M1, k1), mat_row(M, 1n+k1), hrow)),
        Equal.cong(V.QMat(), V.QMat(), t => Con{mat_row(M1, k1), t},
          mat_drop_row(M, 1n+k1), mat_drop_row(M1, k1),
          Equal.sym(V.QMat(), mat_drop_row(M1, k1), mat_drop_row(M, 1n+k1), hdrop)))
      +hk1_lt = nat_lt_trans(k1, 1n+k1, 1n+m, nat_lt_succ_self(k1), hk1)
      +hih = mat_det_move_row_top(m, k1, M1, hm1, hk1_lt)
      +hsw = mat_det_n_swap_adj(1n+m, M, k1, hm, hk1)
      B.Q.eq_trans(
        mat_det_n(1n+m, Con{mat_row(M, 1n+k1), mat_drop_row(M, 1n+k1)}),
        B.Q.mul(alt_sign(k1), mat_det_n(1n+m, M1)),
        B.Q.mul(B.Q.neg(alt_sign(k1)), mat_det_n(1n+m, M)),
        B.Q.eq_trans(
          mat_det_n(1n+m, Con{mat_row(M, 1n+k1), mat_drop_row(M, 1n+k1)}),
          mat_det_n(1n+m, Con{mat_row(M1, k1), mat_drop_row(M1, k1)}),
          B.Q.mul(alt_sign(k1), mat_det_n(1n+m, M1)),
          q_eq_of_eq(mat_det_n(1n+m, Con{mat_row(M, 1n+k1), mat_drop_row(M, 1n+k1)}),
            mat_det_n(1n+m, Con{mat_row(M1, k1), mat_drop_row(M1, k1)}),
            Equal.cong(V.QMat(), B.Q, t => mat_det_n(1n+m, t),
              Con{mat_row(M, 1n+k1), mat_drop_row(M, 1n+k1)}, Con{mat_row(M1, k1), mat_drop_row(M1, k1)}, hmove_eq)),
          hih),
        B.Q.eq_trans(
          B.Q.mul(alt_sign(k1), mat_det_n(1n+m, M1)),
          B.Q.mul(alt_sign(k1), B.Q.neg(mat_det_n(1n+m, M))),
          B.Q.mul(B.Q.neg(alt_sign(k1)), mat_det_n(1n+m, M)),
          B.Q.mul_congr_r(alt_sign(k1), mat_det_n(1n+m, M1), B.Q.neg(mat_det_n(1n+m, M)), hsw),
          R.Ring.q_eq({Con{alt_sign(k1), Con{mat_det_n(1n+m, M), Nil{}}} : R.QEnv()},
            R.QMul{R.QV{0}, R.QNeg{R.QV{1}}}, R.QMul{R.QNeg{R.QV{0}}, R.QV{1}}, {==})))

def mat_drop_row_set_row_same(+M: V.QMat(), +k: Nat, +v: V.QVec()) ->
  {mat_drop_row(mat_set_row(M, k, v), k) == mat_drop_row(M, k) : V.QMat()}:
  match M k:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{+r, +rest} 1n+k1:
      Equal.cong(V.QMat(), V.QMat(), t => Con{r, t},
        mat_drop_row(mat_set_row(rest, k1, v), k1), mat_drop_row(rest, k1),
        mat_drop_row_set_row_same(rest, k1, v))

type ExpandRowEnv is Data:
  MkExpandRowEnv{m: Nat, A: V.QMat(), k: Nat, v: V.QVec()}

def expand_row_term(+e: ExpandRowEnv, +j: Nat) -> B.Q:
  match e:
    case MkExpandRowEnv{m, A, k, v}: B.Q.mul(V.qvec_at(v, j), mat_cofactor_n(1n+m, A, k, j))

def expand_row_go_eq_det_go(+m: Nat, +A: V.QMat(), +k: Nat, +v: V.QVec(), +rem: Nat, +j: Nat) ->
  B.Q.eq(
    V.qsum_from(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, v}, rem, j),
    B.Q.mul(alt_sign(k), mat_det_go(1n+m, rem, j, Con{v, mat_drop_row(A, k)}))):
  match rem:
    case 0n:
      B.Q.eq_sym(B.Q.mul(alt_sign(k), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(alt_sign(k)))
    case 1n+r1:
      +d = mat_det_n(m, mat_minor(A, k, j))
      +hhead = B.Q.eq_trans(
        B.Q.mul(V.qvec_at(v, j), B.Q.mul(alt_sign(Nat.add(k, j)), d)),
        B.Q.mul(V.qvec_at(v, j), B.Q.mul(B.Q.mul(alt_sign(k), alt_sign(j)), d)),
        B.Q.mul(alt_sign(k), B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(v, j), d))),
        B.Q.mul_congr_r(V.qvec_at(v, j), B.Q.mul(alt_sign(Nat.add(k, j)), d),
          B.Q.mul(B.Q.mul(alt_sign(k), alt_sign(j)), d),
          B.Q.mul_congr(alt_sign(Nat.add(k, j)), B.Q.mul(alt_sign(k), alt_sign(j)), d, d,
            alt_sign_add(k, j), B.Q.eq_refl(d))),
        R.Ring.q_eq(
          {Con{V.qvec_at(v, j), Con{alt_sign(k), Con{alt_sign(j), Con{d, Nil{}}}}} : R.QEnv()},
          R.QMul{R.QV{0}, R.QMul{R.QMul{R.QV{1}, R.QV{2}}, R.QV{3}}},
          R.QMul{R.QV{1}, R.QMul{R.QV{2}, R.QMul{R.QV{0}, R.QV{3}}}}, {==}))
      +htail = expand_row_go_eq_det_go(m, A, k, v, r1, 1n+j)
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(V.qvec_at(v, j), B.Q.mul(alt_sign(Nat.add(k, j)), d)),
          V.qsum_from(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, v}, r1, 1n+j)),
        B.Q.add(B.Q.mul(alt_sign(k), B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(v, j), d))),
          B.Q.mul(alt_sign(k), mat_det_go(1n+m, r1, 1n+j, Con{v, mat_drop_row(A, k)}))),
        B.Q.mul(alt_sign(k),
          B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(v, j), d)),
            mat_det_go(1n+m, r1, 1n+j, Con{v, mat_drop_row(A, k)}))),
        B.Q.add_congr(
          B.Q.mul(V.qvec_at(v, j), B.Q.mul(alt_sign(Nat.add(k, j)), d)),
          B.Q.mul(alt_sign(k), B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(v, j), d))),
          V.qsum_from(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, v}, r1, 1n+j),
          B.Q.mul(alt_sign(k), mat_det_go(1n+m, r1, 1n+j, Con{v, mat_drop_row(A, k)})),
          hhead, htail),
        B.Q.eq_sym(
          B.Q.mul(alt_sign(k),
            B.Q.add(B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(v, j), d)),
              mat_det_go(1n+m, r1, 1n+j, Con{v, mat_drop_row(A, k)}))),
          B.Q.add(B.Q.mul(alt_sign(k), B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(v, j), d))),
            B.Q.mul(alt_sign(k), mat_det_go(1n+m, r1, 1n+j, Con{v, mat_drop_row(A, k)}))),
          B.Q.mul_add(alt_sign(k), B.Q.mul(alt_sign(j), B.Q.mul(V.qvec_at(v, j), d)),
            mat_det_go(1n+m, r1, 1n+j, Con{v, mat_drop_row(A, k)}))))

def mat_det_expand_row_vec(+m: Nat, +A: V.QMat(), +k: Nat, +v: V.QVec(),
  +hm: {mat_rows(A) == 1n+m : Nat}, +hk: N.NatLt(k, 1n+m)) ->
  B.Q.eq(
    V.qsum(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, v}, 1n+m),
    mat_det_n(1n+m, mat_set_row(A, k, v))):
  +Ms = mat_set_row(A, k, v)
  +hms = Equal.trans(Nat, mat_rows(Ms), mat_rows(A), 1n+m, mat_set_row_rows(A, k, v), hm)
  +hmove_eq = Equal.trans(V.QMat(),
    Con{v, mat_drop_row(A, k)},
    Con{mat_row(Ms, k), mat_drop_row(A, k)},
    Con{mat_row(Ms, k), mat_drop_row(Ms, k)},
    Equal.cong(V.QVec(), V.QMat(), t => Con{t, mat_drop_row(A, k)}, v, mat_row(Ms, k),
      Equal.sym(V.QVec(), mat_row(Ms, k), v, mat_row_set_row_eq(1n+m, A, k, v, hm, hk))),
    Equal.cong(V.QMat(), V.QMat(), t => Con{mat_row(Ms, k), t}, mat_drop_row(A, k), mat_drop_row(Ms, k),
      Equal.sym(V.QMat(), mat_drop_row(Ms, k), mat_drop_row(A, k), mat_drop_row_set_row_same(A, k, v))))
  +h1 = expand_row_go_eq_det_go(m, A, k, v, 1n+m, 0n)
  +h2 = B.Q.mul_congr_r(alt_sign(k),
    mat_det_n(1n+m, Con{v, mat_drop_row(A, k)}),
    B.Q.mul(alt_sign(k), mat_det_n(1n+m, Ms)),
    B.Q.eq_trans(
      mat_det_n(1n+m, Con{v, mat_drop_row(A, k)}),
      mat_det_n(1n+m, Con{mat_row(Ms, k), mat_drop_row(Ms, k)}),
      B.Q.mul(alt_sign(k), mat_det_n(1n+m, Ms)),
      q_eq_of_eq(mat_det_n(1n+m, Con{v, mat_drop_row(A, k)}),
        mat_det_n(1n+m, Con{mat_row(Ms, k), mat_drop_row(Ms, k)}),
        Equal.cong(V.QMat(), B.Q, t => mat_det_n(1n+m, t),
          Con{v, mat_drop_row(A, k)}, Con{mat_row(Ms, k), mat_drop_row(Ms, k)}, hmove_eq)),
      mat_det_move_row_top(m, k, Ms, hms, hk)))
  +h3 = B.Q.eq_trans(
    B.Q.mul(alt_sign(k), B.Q.mul(alt_sign(k), mat_det_n(1n+m, Ms))),
    B.Q.mul(B.Q.mul(alt_sign(k), alt_sign(k)), mat_det_n(1n+m, Ms)),
    mat_det_n(1n+m, Ms),
    B.Q.eq_sym(B.Q.mul(B.Q.mul(alt_sign(k), alt_sign(k)), mat_det_n(1n+m, Ms)),
      B.Q.mul(alt_sign(k), B.Q.mul(alt_sign(k), mat_det_n(1n+m, Ms))),
      B.Q.mul_assoc(alt_sign(k), alt_sign(k), mat_det_n(1n+m, Ms))),
    B.Q.eq_trans(
      B.Q.mul(B.Q.mul(alt_sign(k), alt_sign(k)), mat_det_n(1n+m, Ms)),
      B.Q.mul(B.Q.one(), mat_det_n(1n+m, Ms)),
      mat_det_n(1n+m, Ms),
      B.Q.mul_congr(B.Q.mul(alt_sign(k), alt_sign(k)), B.Q.one(),
        mat_det_n(1n+m, Ms), mat_det_n(1n+m, Ms), alt_sign_sq(k), B.Q.eq_refl(mat_det_n(1n+m, Ms))),
      B.Q.mul_one_l(mat_det_n(1n+m, Ms))))
  B.Q.eq_trans(
    V.qsum(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, v}, 1n+m),
    B.Q.mul(alt_sign(k), mat_det_n(1n+m, Con{v, mat_drop_row(A, k)})),
    mat_det_n(1n+m, Ms),
    h1,
    B.Q.eq_trans(B.Q.mul(alt_sign(k), mat_det_n(1n+m, Con{v, mat_drop_row(A, k)})),
      B.Q.mul(alt_sign(k), B.Q.mul(alt_sign(k), mat_det_n(1n+m, Ms))),
      mat_det_n(1n+m, Ms), h2, h3))

def mat_det_expand_row(+m: Nat, +A: V.QMat(), +k: Nat,
  +ha: Mat.mat_shape(1n+m, 1n+m, A), +hk: N.NatLt(k, 1n+m)) ->
  B.Q.eq(
    V.qsum(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, mat_row(A, k)}, 1n+m),
    mat_det(A)):
  B.Q.eq_trans(
    V.qsum(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, mat_row(A, k)}, 1n+m),
    mat_det_n(1n+m, mat_set_row(A, k, mat_row(A, k))),
    mat_det(A),
    mat_det_expand_row_vec(m, A, k, mat_row(A, k), mat_shape_rows(1n+m, 1n+m, A, ha), hk),
    q_eq_of_eq(mat_det_n(1n+m, mat_set_row(A, k, mat_row(A, k))), mat_det(A),
      Equal.trans(B.Q, mat_det_n(1n+m, mat_set_row(A, k, mat_row(A, k))), mat_det_n(1n+m, A), mat_det(A),
        Equal.cong(V.QMat(), B.Q, t => mat_det_n(1n+m, t), mat_set_row(A, k, mat_row(A, k)), A, mat_set_row_self(A, k)),
        Equal.sym(B.Q, mat_det(A), mat_det_n(1n+m, A), mat_det_eq_n(1n+m, A, ha)))))

# --- `A * adj(A) = det(A) * I` ---

type MulAdjSumEnv is Data:
  MkMulAdjSumEnv{m: Nat, A: V.QMat(), ha: Mat.mat_shape(1n+m, 1n+m, A), i: Nat, k: Nat, hk: N.NatLt(k, 1n+m)}

def MulAdjSumEnv.n(+e: MulAdjSumEnv) -> Nat:
  match e:
    case MkMulAdjSumEnv{m, _, _, _, _, _}: 1n+m

def mul_adj_to_mul(+e: MulAdjSumEnv) -> MulEnv:
  match e:
    case MkMulAdjSumEnv{_, A, _, i, k, _}: MkMulEnv{A, mat_adj(A), i, k}

def mul_adj_to_exp(+e: MulAdjSumEnv) -> ExpandRowEnv:
  match e:
    case MkMulAdjSumEnv{m, A, _, i, k, _}: MkExpandRowEnv{m, A, k, mat_row(A, i)}

def mul_adj_lhs_term(+e: MulAdjSumEnv, +j: Nat) -> B.Q:
  mul_term(mul_adj_to_mul(e), j)

def mul_adj_rhs_term(+e: MulAdjSumEnv, +j: Nat) -> B.Q:
  expand_row_term(mul_adj_to_exp(e), j)

def mul_adj_terms_eq(+e: MulAdjSumEnv, +j: Nat, hj: N.NatLt(j, MulAdjSumEnv.n(e))) ->
  B.Q.eq(mul_adj_lhs_term(e, j), mul_adj_rhs_term(e, j)):
  match e hj:
    case MkMulAdjSumEnv{m, A, ha, i, k, hk} hj0:
      B.Q.mul_congr(
        Mat.mat_at(A, i, j), V.qvec_at(mat_row(A, i), j),
        Mat.mat_at(mat_adj(A), j, k), mat_cofactor_n(1n+m, A, k, j),
        q_eq_of_eq(Mat.mat_at(A, i, j), V.qvec_at(mat_row(A, i), j), mat_at_eq_row_at(A, i, j)),
        q_eq_of_eq(Mat.mat_at(mat_adj(A), j, k), mat_cofactor_n(1n+m, A, k, j),
          mat_at_adj(1n+m, A, j, k, ha, hj0, hk)))

type MulAdjEnv is Data:
  MkMulAdjEnv{n: Nat, A: V.QMat(), ha: Mat.mat_shape(n, n, A)}

def MulAdjEnv.n(+e: MulAdjEnv) -> Nat:
  match e:
    case MkMulAdjEnv{n, _, _}: n

def MulAdjEnv.lhs(+e: MulAdjEnv) -> V.QMat():
  match e:
    case MkMulAdjEnv{n, A, _}: Mat.mat_mul(n, A, mat_adj(A))

def MulAdjEnv.rhs(+e: MulAdjEnv) -> V.QMat():
  match e:
    case MkMulAdjEnv{n, A, _}: mat_scale(mat_det(A), Mat.mat_id(n))

def mul_adj_entry_case(+m: Nat, +A: V.QMat(), +i: Nat, +k: Nat,
  +ha: Mat.mat_shape(1n+m, 1n+m, A), +hi: N.NatLt(i, 1n+m), +hk: N.NatLt(k, 1n+m),
  dec: B.POr<&2, &2, {i == k : Nat}, NatNe(i, k)>) ->
  B.Q.eq(mat_det_n(1n+m, mat_set_row(A, k, mat_row(A, i))),
         Mat.mat_at(mat_scale(mat_det(A), Mat.mat_id(1n+m)), i, k)):
  match dec:
    case B.OrL{+hik}:
      +hs = Equal.trans(V.QMat(), mat_set_row(A, k, mat_row(A, i)), mat_set_row(A, k, mat_row(A, k)), A,
        Equal.cong(Nat, V.QMat(), t => mat_set_row(A, k, mat_row(A, t)), i, k, hik),
        mat_set_row_self(A, k))
      +hlhs = q_eq_of_eq(mat_det_n(1n+m, mat_set_row(A, k, mat_row(A, i))), mat_det(A),
        Equal.trans(B.Q, mat_det_n(1n+m, mat_set_row(A, k, mat_row(A, i))), mat_det_n(1n+m, A), mat_det(A),
          Equal.cong(V.QMat(), B.Q, t => mat_det_n(1n+m, t), mat_set_row(A, k, mat_row(A, i)), A, hs),
          Equal.sym(B.Q, mat_det(A), mat_det_n(1n+m, A), mat_det_eq_n(1n+m, A, ha))))
      +hid = Equal.trans(B.Q, Mat.mat_at(Mat.mat_id(1n+m), i, k), V.qvec_at(Mat.qvec_basis(1n+m, i), k), B.Q.one(),
        mat_at_id(1n+m, i, k, hi),
        Equal.trans(B.Q, V.qvec_at(Mat.qvec_basis(1n+m, i), k), V.qvec_at(Mat.qvec_basis(1n+m, i), i), B.Q.one(),
          Equal.cong(Nat, B.Q, t => V.qvec_at(Mat.qvec_basis(1n+m, i), t), k, i, Equal.sym(Nat, i, k, hik)),
          qvec_at_basis_diag(1n+m, i, hi)))
      +hrhs = B.Q.eq_trans(Mat.mat_at(mat_scale(mat_det(A), Mat.mat_id(1n+m)), i, k),
        B.Q.mul(mat_det(A), Mat.mat_at(Mat.mat_id(1n+m), i, k)), mat_det(A),
        mat_at_scale(mat_det(A), Mat.mat_id(1n+m), i, k),
        B.Q.eq_trans(B.Q.mul(mat_det(A), Mat.mat_at(Mat.mat_id(1n+m), i, k)),
          B.Q.mul(mat_det(A), B.Q.one()), mat_det(A),
          B.Q.mul_congr_r(mat_det(A), Mat.mat_at(Mat.mat_id(1n+m), i, k), B.Q.one(),
            q_eq_of_eq(Mat.mat_at(Mat.mat_id(1n+m), i, k), B.Q.one(), hid)),
          B.Q.mul_one_r(mat_det(A))))
      B.Q.eq_trans(mat_det_n(1n+m, mat_set_row(A, k, mat_row(A, i))), mat_det(A),
        Mat.mat_at(mat_scale(mat_det(A), Mat.mat_id(1n+m)), i, k),
        hlhs, B.Q.eq_sym(Mat.mat_at(mat_scale(mat_det(A), Mat.mat_id(1n+m)), i, k), mat_det(A), hrhs))
    case B.OrR{+hne}:
      +Ms = mat_set_row(A, k, mat_row(A, i))
      +hMs = mat_shape_set_row(1n+m, 1n+m, A, k, mat_row(A, i), ha, mat_row_len(1n+m, 1n+m, A, ha, i, hi))
      +hrow_k = mat_row_set_row_eq(1n+m, A, k, mat_row(A, i), mat_shape_rows(1n+m, 1n+m, A, ha), hk)
      +hrow_i = mat_row_set_row_ne(A, k, i, mat_row(A, i), he => nat_ne_to_not(i, k, hne, Equal.sym(Nat, k, i, he)))
      +hdup = V.qvec_eq_of_eq(mat_row(Ms, i), mat_row(Ms, k),
        Equal.trans(V.QVec(), mat_row(Ms, i), mat_row(A, i), mat_row(Ms, k),
          hrow_i, Equal.sym(V.QVec(), mat_row(Ms, k), mat_row(A, i), hrow_k)))
      +hlhs = B.Q.eq_trans(mat_det_n(1n+m, Ms), mat_det(Ms), B.Q.zero(),
        q_eq_of_eq(mat_det_n(1n+m, Ms), mat_det(Ms), Equal.sym(B.Q, mat_det(Ms), mat_det_n(1n+m, Ms), mat_det_eq_n(1n+m, Ms, hMs))),
        mat_det_dup_row_zero(1n+m, Ms, i, k, hMs, hi, hk, he => nat_ne_to_not(i, k, hne, he), hdup))
      +hid = Equal.trans(B.Q, Mat.mat_at(Mat.mat_id(1n+m), i, k), V.qvec_at(Mat.qvec_basis(1n+m, i), k), B.Q.zero(),
        mat_at_id(1n+m, i, k, hi),
        qvec_at_basis_ne(1n+m, i, k, he => nat_ne_to_not(i, k, hne, he)))
      +hrhs = B.Q.eq_trans(Mat.mat_at(mat_scale(mat_det(A), Mat.mat_id(1n+m)), i, k),
        B.Q.mul(mat_det(A), Mat.mat_at(Mat.mat_id(1n+m), i, k)), B.Q.zero(),
        mat_at_scale(mat_det(A), Mat.mat_id(1n+m), i, k),
        B.Q.eq_trans(B.Q.mul(mat_det(A), Mat.mat_at(Mat.mat_id(1n+m), i, k)),
          B.Q.mul(mat_det(A), B.Q.zero()), B.Q.zero(),
          B.Q.mul_congr_r(mat_det(A), Mat.mat_at(Mat.mat_id(1n+m), i, k), B.Q.zero(),
            q_eq_of_eq(Mat.mat_at(Mat.mat_id(1n+m), i, k), B.Q.zero(), hid)),
          B.Q.mul_zero_r(mat_det(A))))
      B.Q.eq_trans(mat_det_n(1n+m, Ms), B.Q.zero(), Mat.mat_at(mat_scale(mat_det(A), Mat.mat_id(1n+m)), i, k),
        hlhs, B.Q.eq_sym(Mat.mat_at(mat_scale(mat_det(A), Mat.mat_id(1n+m)), i, k), B.Q.zero(), hrhs))

def mul_adj.entry(+e: MulAdjEnv, +i: Nat, +k: Nat,
  hi: N.NatLt(i, MulAdjEnv.n(e)), hk: N.NatLt(k, MulAdjEnv.n(e))) ->
  B.Q.eq(Mat.mat_at(MulAdjEnv.lhs(e), i, k), Mat.mat_at(MulAdjEnv.rhs(e), i, k)):
  match e hi hk:
    case MkMulAdjEnv{0n, A, _} hi0 _:
      B.Empty.elim(B.Q.eq(Mat.mat_at(Mat.mat_mul(0n, A, mat_adj(A)), i, k),
        Mat.mat_at(mat_scale(mat_det(A), Nil{}), i, k)), nat_lt_zero(i, hi0))
    case MkMulAdjEnv{1n+m, A, ha} +hi0 +hk0:
      +hadj = mat_shape_adj(1n+m, A, ha)
      +h1 = mat_at_mul_qsum_lt(1n+m, 1n+m, 1n+m, A, mat_adj(A), ha, hadj, i, k, hi0, hk0)
      +h2 = qsum_eq_lt(~MulAdjSumEnv, ~MulAdjSumEnv.n, ~mul_adj_lhs_term, ~mul_adj_rhs_term,
        ~mul_adj_terms_eq, MkMulAdjSumEnv{m, A, ha, i, k, hk0})
      +h3 = mat_det_expand_row_vec(m, A, k, mat_row(A, i), mat_shape_rows(1n+m, 1n+m, A, ha), hk0)
      +h4 = mul_adj_entry_case(m, A, i, k, ha, hi0, hk0, N.nat_trichotomy(i, k))
      B.Q.eq_trans(
        Mat.mat_at(Mat.mat_mul(1n+m, A, mat_adj(A)), i, k),
        mat_det_n(1n+m, mat_set_row(A, k, mat_row(A, i))),
        Mat.mat_at(mat_scale(mat_det(A), Mat.mat_id(1n+m)), i, k),
        B.Q.eq_trans(
          Mat.mat_at(Mat.mat_mul(1n+m, A, mat_adj(A)), i, k),
          V.qsum(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, mat_row(A, i)}, 1n+m),
          mat_det_n(1n+m, mat_set_row(A, k, mat_row(A, i))),
          B.Q.eq_trans(
            Mat.mat_at(Mat.mat_mul(1n+m, A, mat_adj(A)), i, k),
            V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, mat_adj(A), i, k}, 1n+m),
            V.qsum(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, mat_row(A, i)}, 1n+m),
            h1,
            B.Q.eq_trans(
              V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, mat_adj(A), i, k}, 1n+m),
              V.qsum(~MulAdjSumEnv, ~mul_adj_lhs_term, MkMulAdjSumEnv{m, A, ha, i, k, hk0}, 1n+m),
              V.qsum(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, mat_row(A, i)}, 1n+m),
              B.Q.eq_sym(
                V.qsum(~MulAdjSumEnv, ~mul_adj_lhs_term, MkMulAdjSumEnv{m, A, ha, i, k, hk0}, 1n+m),
                V.qsum(~MulEnv, ~mul_term, MkMulEnv{A, mat_adj(A), i, k}, 1n+m),
                qsum_from_reindex(~MulAdjSumEnv, ~MulEnv, ~mul_adj_lhs_term, ~mul_term, ~mul_adj_to_mul,
                  ~(+x => +t => B.Q.eq_refl(mul_adj_lhs_term(x, t))), MkMulAdjSumEnv{m, A, ha, i, k, hk0}, 1n+m, 0n)),
              B.Q.eq_trans(
                V.qsum(~MulAdjSumEnv, ~mul_adj_lhs_term, MkMulAdjSumEnv{m, A, ha, i, k, hk0}, 1n+m),
                V.qsum(~MulAdjSumEnv, ~mul_adj_rhs_term, MkMulAdjSumEnv{m, A, ha, i, k, hk0}, 1n+m),
                V.qsum(~ExpandRowEnv, ~expand_row_term, MkExpandRowEnv{m, A, k, mat_row(A, i)}, 1n+m),
                h2,
                qsum_from_reindex(~MulAdjSumEnv, ~ExpandRowEnv, ~mul_adj_rhs_term, ~expand_row_term, ~mul_adj_to_exp,
                  ~(+x => +t => B.Q.eq_refl(mul_adj_rhs_term(x, t))), MkMulAdjSumEnv{m, A, ha, i, k, hk0}, 1n+m, 0n)))),
          h3),
        h4)

def mat_mul_adj_eq_det_id(+n: Nat, +A: V.QMat(), +ha: Mat.mat_shape(n, n, A)) ->
  Mat.mat_eq(Mat.mat_mul(n, A, mat_adj(A)), mat_scale(mat_det(A), Mat.mat_id(n))):
  mat_eq_of_at_lt(~MulAdjEnv, ~MulAdjEnv.n, ~MulAdjEnv.n, ~MulAdjEnv.lhs, ~MulAdjEnv.rhs, ~mul_adj.entry,
    MkMulAdjEnv{n, A, ha},
    Mat.mat_shape_mul(n, n, n, A, mat_adj(A), ha, mat_shape_adj(n, A, ha)),
    mat_shape_scale(n, n, mat_det(A), Mat.mat_id(n), Mat.mat_shape_id(n)))

# --- `adj(A^T) = adj(A)^T`, `adj(A) * A = det(A) * I`, and Ribet-Cramer Cancellation ---

type AdjTransEnv is Data:
  MkAdjTransEnv{n: Nat, A: V.QMat(), ha: Mat.mat_shape(n, n, A)}

def AdjTransEnv.n(+e: AdjTransEnv) -> Nat:
  match e:
    case MkAdjTransEnv{n, _, _}: n

def AdjTransEnv.lhs(+e: AdjTransEnv) -> V.QMat():
  match e:
    case MkAdjTransEnv{n, A, _}: mat_adj(Mat.mat_transpose(n, A))

def AdjTransEnv.rhs(+e: AdjTransEnv) -> V.QMat():
  match e:
    case MkAdjTransEnv{n, A, _}: Mat.mat_transpose(n, mat_adj(A))

def adj_trans.entry(+e: AdjTransEnv, +i: Nat, +j: Nat,
  hi: N.NatLt(i, AdjTransEnv.n(e)), hj: N.NatLt(j, AdjTransEnv.n(e))) ->
  B.Q.eq(Mat.mat_at(AdjTransEnv.lhs(e), i, j), Mat.mat_at(AdjTransEnv.rhs(e), i, j)):
  match e hi hj:
    case MkAdjTransEnv{0n, A, _} hi0 _:
      B.Empty.elim(B.Q.eq(Mat.mat_at(mat_adj(Nil{}), i, j), Mat.mat_at(Nil{}, i, j)), nat_lt_zero(i, hi0))
    case MkAdjTransEnv{1n+m, A, ha} +hi0 +hj0:
      +At = Mat.mat_transpose(1n+m, A)
      +hAt = Mat.mat_shape_transpose(1n+m, 1n+m, A, ha)
      +hadj = mat_shape_adj(1n+m, A, ha)
      +hL = q_eq_of_eq(Mat.mat_at(mat_adj(At), i, j), mat_cofactor_n(1n+m, At, j, i),
        mat_at_adj(1n+m, At, i, j, hAt, hi0, hj0))
      +hR = q_eq_of_eq(Mat.mat_at(Mat.mat_transpose(1n+m, mat_adj(A)), i, j), mat_cofactor_n(1n+m, A, i, j),
        Equal.trans(B.Q, Mat.mat_at(Mat.mat_transpose(1n+m, mat_adj(A)), i, j), Mat.mat_at(mat_adj(A), j, i),
          mat_cofactor_n(1n+m, A, i, j),
          Mat.mat_at_transpose(1n+m, mat_adj(A), mat_shape_all_len(1n+m, 1n+m, mat_adj(A), hadj), i, j),
          mat_at_adj(1n+m, A, j, i, ha, hj0, hi0)))
      +hmin_s = mat_shape_minor(m, m, A, i, j, ha, hi0, hj0)
      +hmin_t_s = Mat.mat_shape_transpose(m, m, mat_minor(A, i, j), hmin_s)
      +hmin_det = B.Q.eq_trans(
        mat_det_n(m, mat_minor(At, j, i)),
        mat_det(Mat.mat_transpose(m, mat_minor(A, i, j))),
        mat_det_n(m, mat_minor(A, i, j)),
        B.Q.eq_trans(mat_det_n(m, mat_minor(At, j, i)),
          mat_det_n(m, Mat.mat_transpose(m, mat_minor(A, i, j))),
          mat_det(Mat.mat_transpose(m, mat_minor(A, i, j))),
          mat_det_n_congr(m, mat_minor(At, j, i), Mat.mat_transpose(m, mat_minor(A, i, j)),
            mat_minor_transpose(m, m, A, ha, i, j, hi0, hj0)),
          q_eq_of_eq(mat_det_n(m, Mat.mat_transpose(m, mat_minor(A, i, j))),
            mat_det(Mat.mat_transpose(m, mat_minor(A, i, j))),
            Equal.sym(B.Q, mat_det(Mat.mat_transpose(m, mat_minor(A, i, j))),
              mat_det_n(m, Mat.mat_transpose(m, mat_minor(A, i, j))),
              mat_det_eq_n(m, Mat.mat_transpose(m, mat_minor(A, i, j)), hmin_t_s)))),
        B.Q.eq_trans(mat_det(Mat.mat_transpose(m, mat_minor(A, i, j))),
          mat_det(mat_minor(A, i, j)), mat_det_n(m, mat_minor(A, i, j)),
          mat_det_transpose(m, mat_minor(A, i, j), hmin_s),
          q_eq_of_eq(mat_det(mat_minor(A, i, j)), mat_det_n(m, mat_minor(A, i, j)),
            mat_det_eq_n(m, mat_minor(A, i, j), hmin_s))))
      +hcof = B.Q.mul_congr(
        alt_sign(Nat.add(j, i)), alt_sign(Nat.add(i, j)),
        mat_det_n(m, mat_minor(At, j, i)), mat_det_n(m, mat_minor(A, i, j)),
        q_eq_of_eq(alt_sign(Nat.add(j, i)), alt_sign(Nat.add(i, j)), alt_sign_comm(j, i)),
        hmin_det)
      B.Q.eq_trans(Mat.mat_at(mat_adj(At), i, j), mat_cofactor_n(1n+m, A, i, j),
        Mat.mat_at(Mat.mat_transpose(1n+m, mat_adj(A)), i, j),
        B.Q.eq_trans(Mat.mat_at(mat_adj(At), i, j), mat_cofactor_n(1n+m, At, j, i),
          mat_cofactor_n(1n+m, A, i, j), hL, hcof),
        B.Q.eq_sym(Mat.mat_at(Mat.mat_transpose(1n+m, mat_adj(A)), i, j), mat_cofactor_n(1n+m, A, i, j), hR))

def mat_adj_transpose(+n: Nat, +A: V.QMat(), +ha: Mat.mat_shape(n, n, A)) ->
  Mat.mat_eq(mat_adj(Mat.mat_transpose(n, A)), Mat.mat_transpose(n, mat_adj(A))):
  mat_eq_of_at_lt(~AdjTransEnv, ~AdjTransEnv.n, ~AdjTransEnv.n, ~AdjTransEnv.lhs, ~AdjTransEnv.rhs,
    ~adj_trans.entry, MkAdjTransEnv{n, A, ha},
    mat_shape_adj(n, Mat.mat_transpose(n, A), Mat.mat_shape_transpose(n, n, A, ha)),
    Mat.mat_shape_transpose(n, n, mat_adj(A), mat_shape_adj(n, A, ha)))

def mat_adj_mul_eq_det_id(+n: Nat, +A: V.QMat(), +ha: Mat.mat_shape(n, n, A)) ->
  Mat.mat_eq(Mat.mat_mul(n, mat_adj(A), A), mat_scale(mat_det(A), Mat.mat_id(n))):
  +At = Mat.mat_transpose(n, A)
  +hAt = Mat.mat_shape_transpose(n, n, A, ha)
  +hadj = mat_shape_adj(n, A, ha)
  +hadj_t = Mat.mat_shape_transpose(n, n, mat_adj(A), hadj)
  +hadj_At = mat_shape_adj(n, At, hAt)
  # (adj(A) * A)^T == A^T * adj(A)^T == A^T * adj(A^T) == det(A^T) * I == det(A) * I
  +h_tr = Mat.mat_eq_trans(
    Mat.mat_transpose(n, Mat.mat_mul(n, mat_adj(A), A)),
    Mat.mat_mul(n, At, mat_adj(At)),
    mat_scale(mat_det(A), Mat.mat_id(n)),
    Mat.mat_eq_trans(
      Mat.mat_transpose(n, Mat.mat_mul(n, mat_adj(A), A)),
      Mat.mat_mul(n, At, Mat.mat_transpose(n, mat_adj(A))),
      Mat.mat_mul(n, At, mat_adj(At)),
      mat_mul_transpose(n, n, n, mat_adj(A), A, hadj, ha),
      mat_mul_congr(n, n, At, At, Mat.mat_transpose(n, mat_adj(A)), mat_adj(At), hadj_t, hadj_At,
        Mat.mat_eq_refl(At),
        Mat.mat_eq_sym(mat_adj(At), Mat.mat_transpose(n, mat_adj(A)), mat_adj_transpose(n, A, ha)))),
    Mat.mat_eq_trans(
      Mat.mat_mul(n, At, mat_adj(At)),
      mat_scale(mat_det(At), Mat.mat_id(n)),
      mat_scale(mat_det(A), Mat.mat_id(n)),
      mat_mul_adj_eq_det_id(n, At, hAt),
      mat_scale_congr(mat_det(At), mat_det(A), Mat.mat_id(n), Mat.mat_id(n),
        mat_det_transpose(n, A, ha), Mat.mat_eq_refl(Mat.mat_id(n)))))
  # Take transpose of both sides and use (M^T)^T == M and (d * I)^T == d * I!
  +hM = Mat.mat_shape_mul(n, n, n, mat_adj(A), A, hadj, ha)
  +hMt = Mat.mat_shape_transpose(n, n, Mat.mat_mul(n, mat_adj(A), A), hM)
  +hS = mat_shape_scale(n, n, mat_det(A), Mat.mat_id(n), Mat.mat_shape_id(n))
  Mat.mat_eq_trans(
    Mat.mat_mul(n, mat_adj(A), A),
    Mat.mat_transpose(n, Mat.mat_transpose(n, Mat.mat_mul(n, mat_adj(A), A))),
    mat_scale(mat_det(A), Mat.mat_id(n)),
    Mat.mat_eq_sym(Mat.mat_transpose(n, Mat.mat_transpose(n, Mat.mat_mul(n, mat_adj(A), A))),
      Mat.mat_mul(n, mat_adj(A), A), Mat.mat_transpose_involutive(n, n, Mat.mat_mul(n, mat_adj(A), A), hM)),
    Mat.mat_eq_trans(
      Mat.mat_transpose(n, Mat.mat_transpose(n, Mat.mat_mul(n, mat_adj(A), A))),
      Mat.mat_transpose(n, mat_scale(mat_det(A), Mat.mat_id(n))),
      mat_scale(mat_det(A), Mat.mat_id(n)),
      mat_transpose_congr(n, n, Mat.mat_transpose(n, Mat.mat_mul(n, mat_adj(A), A)),
        mat_scale(mat_det(A), Mat.mat_id(n)), hMt, hS, h_tr),
      Mat.mat_eq_trans(
        Mat.mat_transpose(n, mat_scale(mat_det(A), Mat.mat_id(n))),
        mat_scale(mat_det(A), Mat.mat_transpose(n, Mat.mat_id(n))),
        mat_scale(mat_det(A), Mat.mat_id(n)),
        mat_scale_transpose(n, n, mat_det(A), Mat.mat_id(n), Mat.mat_shape_id(n)),
        mat_scale_congr(mat_det(A), mat_det(A), Mat.mat_transpose(n, Mat.mat_id(n)), Mat.mat_id(n),
          B.Q.eq_refl(mat_det(A)), mat_transpose_id(n)))))

# Denominator-free Ribet-Cramer left cancellation:
# If `A * Y == Z` (with `A` square `n x n`, `Y, Z` shape `n x c`), then `adj(A) * Z == det(A) * Y`!
def ribet_cramer_left(+n: Nat, +c: Nat, +A: V.QMat(), +Y: V.QMat(), +Z: V.QMat(),
  +ha: Mat.mat_shape(n, n, A), +hy: Mat.mat_shape(n, c, Y), +hz: Mat.mat_shape(n, c, Z),
  heq: Mat.mat_eq(Mat.mat_mul(c, A, Y), Z)) ->
  Mat.mat_eq(Mat.mat_mul(c, mat_adj(A), Z), mat_scale(mat_det(A), Y)):
  +hadj = mat_shape_adj(n, A, ha)
  +hAY = Mat.mat_shape_mul(n, n, c, A, Y, ha, hy)
  Mat.mat_eq_trans(
    Mat.mat_mul(c, mat_adj(A), Z),
    Mat.mat_mul(c, mat_adj(A), Mat.mat_mul(c, A, Y)),
    mat_scale(mat_det(A), Y),
    mat_mul_congr(n, c, mat_adj(A), mat_adj(A), Z, Mat.mat_mul(c, A, Y), hz, hAY,
      Mat.mat_eq_refl(mat_adj(A)), Mat.mat_eq_sym(Mat.mat_mul(c, A, Y), Z, heq)),
    Mat.mat_eq_trans(
      Mat.mat_mul(c, mat_adj(A), Mat.mat_mul(c, A, Y)),
      Mat.mat_mul(c, Mat.mat_mul(n, mat_adj(A), A), Y),
      mat_scale(mat_det(A), Y),
      Mat.mat_eq_sym(Mat.mat_mul(c, Mat.mat_mul(n, mat_adj(A), A), Y),
        Mat.mat_mul(c, mat_adj(A), Mat.mat_mul(c, A, Y)),
        mat_mul_assoc(n, n, n, c, mat_adj(A), A, Y, hadj, ha, hy)),
      Mat.mat_eq_trans(
        Mat.mat_mul(c, Mat.mat_mul(n, mat_adj(A), A), Y),
        Mat.mat_mul(c, mat_scale(mat_det(A), Mat.mat_id(n)), Y),
        mat_scale(mat_det(A), Y),
        mat_mul_congr(n, c, Mat.mat_mul(n, mat_adj(A), A), mat_scale(mat_det(A), Mat.mat_id(n)), Y, Y, hy, hy,
          mat_adj_mul_eq_det_id(n, A, ha), Mat.mat_eq_refl(Y)),
        Mat.mat_eq_trans(
          Mat.mat_mul(c, mat_scale(mat_det(A), Mat.mat_id(n)), Y),
          mat_scale(mat_det(A), Mat.mat_mul(c, Mat.mat_id(n), Y)),
          mat_scale(mat_det(A), Y),
          mat_scale_mul_l(c, mat_det(A), Mat.mat_id(n), Y),
          mat_scale_congr(mat_det(A), mat_det(A), Mat.mat_mul(c, Mat.mat_id(n), Y), Y,
            B.Q.eq_refl(mat_det(A)), mat_mul_id_l(n, c, Y, hy))))))

# Congruence of adjugate and determinant of adjugate (for downstream Gram/projection modules):
type AdjCongrEnv is Data:
  MkAdjCongrEnv{n: Nat, A: V.QMat(), B: V.QMat(),
    ha: Mat.mat_shape(n, n, A), hb: Mat.mat_shape(n, n, B), hab: Mat.mat_eq(A, B)}

def AdjCongrEnv.n(+e: AdjCongrEnv) -> Nat:
  match e:
    case MkAdjCongrEnv{n, _, _, _, _, _}: n

def AdjCongrEnv.lhs(+e: AdjCongrEnv) -> V.QMat():
  match e:
    case MkAdjCongrEnv{_, A, _, _, _, _}: mat_adj(A)

def AdjCongrEnv.rhs(+e: AdjCongrEnv) -> V.QMat():
  match e:
    case MkAdjCongrEnv{_, _, B, _, _, _}: mat_adj(B)

def adj_congr.entry(+e: AdjCongrEnv, +i: Nat, +j: Nat,
  hi: N.NatLt(i, AdjCongrEnv.n(e)), hj: N.NatLt(j, AdjCongrEnv.n(e))) ->
  B.Q.eq(Mat.mat_at(AdjCongrEnv.lhs(e), i, j), Mat.mat_at(AdjCongrEnv.rhs(e), i, j)):
  match e hi hj:
    case MkAdjCongrEnv{0n, A, B, _, _, _} hi0 _:
      B.Empty.elim(B.Q.eq(Mat.mat_at(mat_adj(A), i, j), Mat.mat_at(mat_adj(B), i, j)), nat_lt_zero(i, hi0))
    case MkAdjCongrEnv{1n+m, A, B, ha, hb, hab} +hi0 +hj0:
      B.Q.eq_trans(Mat.mat_at(mat_adj(A), i, j), mat_cofactor_n(1n+m, A, j, i), Mat.mat_at(mat_adj(B), i, j),
        q_eq_of_eq(Mat.mat_at(mat_adj(A), i, j), mat_cofactor_n(1n+m, A, j, i), mat_at_adj(1n+m, A, i, j, ha, hi0, hj0)),
        B.Q.eq_trans(mat_cofactor_n(1n+m, A, j, i), mat_cofactor_n(1n+m, B, j, i), Mat.mat_at(mat_adj(B), i, j),
          B.Q.mul_congr_r(alt_sign(Nat.add(j, i)), mat_det_n(m, mat_minor(A, j, i)), mat_det_n(m, mat_minor(B, j, i)),
            mat_det_n_congr(m, mat_minor(A, j, i), mat_minor(B, j, i), mat_minor_congr(A, B, hab, j, i))),
          q_eq_of_eq(mat_cofactor_n(1n+m, B, j, i), Mat.mat_at(mat_adj(B), i, j),
            Equal.sym(B.Q, Mat.mat_at(mat_adj(B), i, j), mat_cofactor_n(1n+m, B, j, i),
              mat_at_adj(1n+m, B, i, j, hb, hi0, hj0)))))

def mat_adj_congr(+n: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: Mat.mat_shape(n, n, A), +hb: Mat.mat_shape(n, n, B), +hab: Mat.mat_eq(A, B)) ->
  Mat.mat_eq(mat_adj(A), mat_adj(B)):
  mat_eq_of_at_lt(~AdjCongrEnv, ~AdjCongrEnv.n, ~AdjCongrEnv.n, ~AdjCongrEnv.lhs, ~AdjCongrEnv.rhs,
    ~adj_congr.entry, MkAdjCongrEnv{n, A, B, ha, hb, hab}, mat_shape_adj(n, A, ha), mat_shape_adj(n, B, hb))

def mat_det_mul_adj(+n: Nat, +A: V.QMat(), +ha: Mat.mat_shape(n, n, A)) ->
  B.Q.eq(B.Q.mul(mat_det(A), mat_det(mat_adj(A))), Mat.q_pow(mat_det(A), n)):
  B.Q.eq_trans(
    B.Q.mul(mat_det(A), mat_det(mat_adj(A))),
    mat_det(Mat.mat_mul(n, A, mat_adj(A))),
    Mat.q_pow(mat_det(A), n),
    B.Q.eq_sym(mat_det(Mat.mat_mul(n, A, mat_adj(A))), B.Q.mul(mat_det(A), mat_det(mat_adj(A))),
      mat_det_mul(n, A, mat_adj(A), ha, mat_shape_adj(n, A, ha))),
    B.Q.eq_trans(
      mat_det(Mat.mat_mul(n, A, mat_adj(A))),
      mat_det(mat_scale(mat_det(A), Mat.mat_id(n))),
      Mat.q_pow(mat_det(A), n),
      mat_det_congr(Mat.mat_mul(n, A, mat_adj(A)), mat_scale(mat_det(A), Mat.mat_id(n)), mat_mul_adj_eq_det_id(n, A, ha)),
      B.Q.eq_trans(
        mat_det(mat_scale(mat_det(A), Mat.mat_id(n))),
        B.Q.mul(Mat.q_pow(mat_det(A), n), mat_det(Mat.mat_id(n))),
        Mat.q_pow(mat_det(A), n),
        mat_det_scale_all(n, mat_det(A), Mat.mat_id(n), Mat.mat_shape_id(n)),
        B.Q.eq_trans(
          B.Q.mul(Mat.q_pow(mat_det(A), n), mat_det(Mat.mat_id(n))),
          B.Q.mul(Mat.q_pow(mat_det(A), n), B.Q.one()),
          Mat.q_pow(mat_det(A), n),
          B.Q.mul_congr_r(Mat.q_pow(mat_det(A), n), mat_det(Mat.mat_id(n)), B.Q.one(), mat_det_id(n)),
          B.Q.mul_one_r(Mat.q_pow(mat_det(A), n))))))

def mat_det_adj_nonzero(+m: Nat, +A: V.QMat(), +ha: Mat.mat_shape(1n+m, 1n+m, A),
  +hnz: V.QNonZero(mat_det(A))) ->
  B.Q.eq(mat_det(mat_adj(A)), Mat.q_pow(mat_det(A), m)):
  q_mul_cancel_l(mat_det(A), mat_det(mat_adj(A)), Mat.q_pow(mat_det(A), m), hnz,
    mat_det_mul_adj(1n+m, A, ha))


# ============================================================================
# Section 5: Concrete Non-Vacuity Witnesses (2x2 and 3x3)
# ============================================================================

def q_nat(+n: Nat) -> B.Q:
  match n:
    case 0n: B.Q.zero()
    case 1n+k: B.Q.add(B.Q.one(), q_nat(k))

# --- 2x2 Witness: W2 = [[2, 1], [3, 5]], det(W2) = 7, adj(W2) = [[5, -1], [-3, 2]] ---

def witness_W2() -> V.QMat():
  Con{Con{q_nat(2n), Con{q_nat(1n), Nil{}}},
    Con{Con{q_nat(3n), Con{q_nat(5n), Nil{}}}, Nil{}}}

def witness_W2_adj_expected() -> V.QMat():
  Con{Con{q_nat(5n), Con{B.Q.neg(q_nat(1n)), Nil{}}},
    Con{Con{B.Q.neg(q_nat(3n)), Con{q_nat(2n), Nil{}}}, Nil{}}}

def witness_Y2() -> V.QMat():
  Con{Con{q_nat(1n), Nil{}}, Con{Con{q_nat(2n), Nil{}}, Nil{}}}

def witness_Z2() -> V.QMat():
  Con{Con{q_nat(4n), Nil{}}, Con{Con{q_nat(13n), Nil{}}, Nil{}}}

def witness_W2_shape() -> Mat.mat_shape(2n, 2n, witness_W2()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}}

def witness_Y2_shape() -> Mat.mat_shape(2n, 1n, witness_Y2()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}}

def witness_Z2_shape() -> Mat.mat_shape(2n, 1n, witness_Z2()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}}

def witness_W2_det() -> B.Q.eq(mat_det(witness_W2()), q_nat(7n)): {==}

def witness_W2_adj() -> Mat.mat_eq(mat_adj(witness_W2()), witness_W2_adj_expected()):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}},
    B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}, Unit{}}}

def witness_W2_adj_mul() ->
  Mat.mat_eq(Mat.mat_mul(2n, mat_adj(witness_W2()), witness_W2()), mat_scale(mat_det(witness_W2()), Mat.mat_id(2n))):
  mat_adj_mul_eq_det_id(2n, witness_W2(), witness_W2_shape())

def witness_W2_mul_adj() ->
  Mat.mat_eq(Mat.mat_mul(2n, witness_W2(), mat_adj(witness_W2())), mat_scale(mat_det(witness_W2()), Mat.mat_id(2n))):
  mat_mul_adj_eq_det_id(2n, witness_W2(), witness_W2_shape())

def witness_W2_system() -> Mat.mat_eq(Mat.mat_mul(1n, witness_W2(), witness_Y2()), witness_Z2()):
  B.AndIntro{B.AndIntro{{==}, Unit{}}, B.AndIntro{B.AndIntro{{==}, Unit{}}, Unit{}}}

def witness_W2_cramer() ->
  Mat.mat_eq(Mat.mat_mul(1n, mat_adj(witness_W2()), witness_Z2()), mat_scale(mat_det(witness_W2()), witness_Y2())):
  ribet_cramer_left(2n, 1n, witness_W2(), witness_Y2(), witness_Z2(),
    witness_W2_shape(), witness_Y2_shape(), witness_Z2_shape(), witness_W2_system())

def witness_W2_cramer_eval() ->
  Mat.mat_eq(Mat.mat_mul(1n, mat_adj(witness_W2()), witness_Z2()),
    Con{Con{q_nat(7n), Nil{}}, Con{Con{q_nat(14n), Nil{}}, Nil{}}}):
  B.AndIntro{B.AndIntro{{==}, Unit{}}, B.AndIntro{B.AndIntro{{==}, Unit{}}, Unit{}}}

# --- 3x3 Witness: W3 = [[1, 2, 0], [0, 1, 3], [2, 0, 1]], det(W3) = 13 ---

def witness_W3() -> V.QMat():
  Con{Con{q_nat(1n), Con{q_nat(2n), Con{q_nat(0n), Nil{}}}},
    Con{Con{q_nat(0n), Con{q_nat(1n), Con{q_nat(3n), Nil{}}}},
      Con{Con{q_nat(2n), Con{q_nat(0n), Con{q_nat(1n), Nil{}}}}, Nil{}}}}

def witness_W3_adj_expected() -> V.QMat():
  Con{Con{q_nat(1n), Con{B.Q.neg(q_nat(2n)), Con{q_nat(6n), Nil{}}}},
    Con{Con{q_nat(6n), Con{q_nat(1n), Con{B.Q.neg(q_nat(3n)), Nil{}}}},
      Con{Con{B.Q.neg(q_nat(2n)), Con{q_nat(4n), Con{q_nat(1n), Nil{}}}}, Nil{}}}}

def witness_Y3() -> V.QMat():
  Con{Con{q_nat(1n), Nil{}}, Con{Con{B.Q.neg(q_nat(1n)), Nil{}}, Con{Con{q_nat(2n), Nil{}}, Nil{}}}}

def witness_Z3() -> V.QMat():
  Con{Con{B.Q.neg(q_nat(1n)), Nil{}}, Con{Con{q_nat(5n), Nil{}}, Con{Con{q_nat(4n), Nil{}}, Nil{}}}}

def witness_W3_shape() -> Mat.mat_shape(3n, 3n, witness_W3()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}}}

def witness_Y3_shape() -> Mat.mat_shape(3n, 1n, witness_Y3()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}}}

def witness_Z3_shape() -> Mat.mat_shape(3n, 1n, witness_Z3()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}}}

def witness_W3_det() -> B.Q.eq(mat_det(witness_W3()), q_nat(13n)): {==}

def witness_W3_adj() -> Mat.mat_eq(mat_adj(witness_W3()), witness_W3_adj_expected()):
  B.AndIntro{
    B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}},
    B.AndIntro{
      B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}},
      B.AndIntro{
        B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}},
        Unit{}}}}

def witness_W3_adj_mul() ->
  Mat.mat_eq(Mat.mat_mul(3n, mat_adj(witness_W3()), witness_W3()), mat_scale(mat_det(witness_W3()), Mat.mat_id(3n))):
  mat_adj_mul_eq_det_id(3n, witness_W3(), witness_W3_shape())

def witness_W3_mul_adj() ->
  Mat.mat_eq(Mat.mat_mul(3n, witness_W3(), mat_adj(witness_W3())), mat_scale(mat_det(witness_W3()), Mat.mat_id(3n))):
  mat_mul_adj_eq_det_id(3n, witness_W3(), witness_W3_shape())

def witness_W3_system() -> Mat.mat_eq(Mat.mat_mul(1n, witness_W3(), witness_Y3()), witness_Z3()):
  B.AndIntro{B.AndIntro{{==}, Unit{}},
    B.AndIntro{B.AndIntro{{==}, Unit{}},
      B.AndIntro{B.AndIntro{{==}, Unit{}}, Unit{}}}}

def witness_W3_cramer() ->
  Mat.mat_eq(Mat.mat_mul(1n, mat_adj(witness_W3()), witness_Z3()), mat_scale(mat_det(witness_W3()), witness_Y3())):
  ribet_cramer_left(3n, 1n, witness_W3(), witness_Y3(), witness_Z3(),
    witness_W3_shape(), witness_Y3_shape(), witness_Z3_shape(), witness_W3_system())

def witness_W3_cramer_eval() ->
  Mat.mat_eq(Mat.mat_mul(1n, mat_adj(witness_W3()), witness_Z3()),
    Con{Con{q_nat(13n), Nil{}}, Con{Con{B.Q.neg(q_nat(13n)), Nil{}}, Con{Con{q_nat(26n), Nil{}}, Nil{}}}}):
  B.AndIntro{B.AndIntro{{==}, Unit{}},
    B.AndIntro{B.AndIntro{{==}, Unit{}},
      B.AndIntro{B.AndIntro{{==}, Unit{}}, Unit{}}}}
