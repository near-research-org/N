import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./vectors.bend as Vec
import ./matrices.bend as Mat
import ./rotation_maps.bend as RM
import ./zig_zag.bend as ZZ

# ============================================================================
# Pure-Rational Graph Tensor Product (`categories/graph_tensor.bend`)
#   - `rot_tensor(~G1, ~G2) : RM.RotGraph` of size `n1 * n2`, degree `d1 * d2`,
#     walk `W_tens = W1 (x) W2`, and symmetric involution `Q * (A1 (x) A2) * P`.
#   - `tensor_spectral_bound`: `s(G1) <= s, s(G2) <= s => s(G1 (x) G2) <= s`
#     over Q (ZERO square roots, pure cloud decomposition).
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
# ============================================================================

# --- 0. Dimension, Kronecker Vector & Rank-1 Matrix Extensionality Helpers ---

def mul_dim_l(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {N.nat_mul(N.nat_mul(a, b), N.nat_mul(c, d)) == N.nat_mul(a, N.nat_mul(N.nat_mul(b, c), d)) : Nat}:
  Equal.trans(Nat, N.nat_mul(N.nat_mul(a, b), N.nat_mul(c, d)), N.nat_mul(a, N.nat_mul(b, N.nat_mul(c, d))), N.nat_mul(a, N.nat_mul(N.nat_mul(b, c), d)),
    N.nat_mul_assoc(a, b, N.nat_mul(c, d)), Equal.cong(Nat, Nat, t => N.nat_mul(a, t), N.nat_mul(b, N.nat_mul(c, d)), N.nat_mul(N.nat_mul(b, c), d), Equal.sym(Nat, N.nat_mul(N.nat_mul(b, c), d), N.nat_mul(b, N.nat_mul(c, d)), N.nat_mul_assoc(b, c, d))))
def vec_kron_ones(+a: Nat, +b: Nat) -> Vec.qvec_eq(ZZ.vec_kron(RM.vec_ones(a), RM.vec_ones(b)), RM.vec_ones(N.nat_mul(a, b))):
  Vec.qvec_eq_trans(ZZ.vec_kron(RM.vec_ones(a), RM.vec_ones(b)), RM.vec_lift(b, RM.vec_ones(a)), RM.vec_ones(N.nat_mul(a, b)), ZZ.vec_kron_ones_r(RM.vec_ones(a), b), Vec.qvec_eq_of_eq(RM.vec_lift(b, RM.vec_ones(a)), RM.vec_ones(N.nat_mul(a, b)), RM.vec_lift_ones(a, b)))
def vec_kron_append_l(+u1: Vec.QVec(), +u2: Vec.QVec(), +v: Vec.QVec()) -> {ZZ.vec_kron(Vec.list_append(B.Q, u1, u2), v) == Vec.list_append(B.Q, ZZ.vec_kron(u1, v), ZZ.vec_kron(u2, v)) : Vec.QVec()}:
  match u1:
    case Nil{}: {==}
    case Con{+a, +us}:
      Equal.trans(Vec.QVec(), Vec.list_append(B.Q, Vec.qvec_scale(a, v), ZZ.vec_kron(Vec.list_append(B.Q, us, u2), v)), Vec.list_append(B.Q, Vec.qvec_scale(a, v), Vec.list_append(B.Q, ZZ.vec_kron(us, v), ZZ.vec_kron(u2, v))),
        Vec.list_append(B.Q, Vec.list_append(B.Q, Vec.qvec_scale(a, v), ZZ.vec_kron(us, v)), ZZ.vec_kron(u2, v)),
        Equal.cong(Vec.QVec(), Vec.QVec(), s => Vec.list_append(B.Q, Vec.qvec_scale(a, v), s), ZZ.vec_kron(Vec.list_append(B.Q, us, u2), v), Vec.list_append(B.Q, ZZ.vec_kron(us, v), ZZ.vec_kron(u2, v)), vec_kron_append_l(us, u2, v)),
        Equal.sym(Vec.QVec(), Vec.list_append(B.Q, Vec.list_append(B.Q, Vec.qvec_scale(a, v), ZZ.vec_kron(us, v)), ZZ.vec_kron(u2, v)), Vec.list_append(B.Q, Vec.qvec_scale(a, v), Vec.list_append(B.Q, ZZ.vec_kron(us, v), ZZ.vec_kron(u2, v))), ZZ.list_append_assoc(B.Q, Vec.qvec_scale(a, v), ZZ.vec_kron(us, v), ZZ.vec_kron(u2, v))))
def vec_kron_scale_l(+a: B.Q, +u: Vec.QVec(), +v: Vec.QVec()) -> Vec.qvec_eq(ZZ.vec_kron(Vec.qvec_scale(a, u), v), Vec.qvec_scale(a, ZZ.vec_kron(u, v))):
  match u:
    case Nil{}: Unit{}
    case Con{+x, +xs}:
      Vec.qvec_eq_trans(Vec.list_append(B.Q, Vec.qvec_scale(B.Q.mul(a, x), v), ZZ.vec_kron(Vec.qvec_scale(a, xs), v)), Vec.list_append(B.Q, Vec.qvec_scale(a, Vec.qvec_scale(x, v)), Vec.qvec_scale(a, ZZ.vec_kron(xs, v))),
        Vec.qvec_scale(a, Vec.list_append(B.Q, Vec.qvec_scale(x, v), ZZ.vec_kron(xs, v))),
        ZZ.qvec_eq_append(Vec.qvec_scale(B.Q.mul(a, x), v), Vec.qvec_scale(a, Vec.qvec_scale(x, v)), ZZ.vec_kron(Vec.qvec_scale(a, xs), v), Vec.qvec_scale(a, ZZ.vec_kron(xs, v)), Vec.qvec_scale_mul(a, x, v), vec_kron_scale_l(a, xs, v)),
        Vec.qvec_eq_of_eq(Vec.list_append(B.Q, Vec.qvec_scale(a, Vec.qvec_scale(x, v)), Vec.qvec_scale(a, ZZ.vec_kron(xs, v))), Vec.qvec_scale(a, Vec.list_append(B.Q, Vec.qvec_scale(x, v), ZZ.vec_kron(xs, v))),
          Equal.sym(Vec.QVec(), Vec.qvec_scale(a, Vec.list_append(B.Q, Vec.qvec_scale(x, v), ZZ.vec_kron(xs, v))), Vec.list_append(B.Q, Vec.qvec_scale(a, Vec.qvec_scale(x, v)), Vec.qvec_scale(a, ZZ.vec_kron(xs, v))), Vec.qvec_scale_append(a, Vec.qvec_scale(x, v), ZZ.vec_kron(xs, v)))))
def vec_kron_assoc(+u: Vec.QVec(), +v: Vec.QVec(), +w: Vec.QVec()) -> Vec.qvec_eq(ZZ.vec_kron(ZZ.vec_kron(u, v), w), ZZ.vec_kron(u, ZZ.vec_kron(v, w))):
  match u:
    case Nil{}: Unit{}
    case Con{+a, +us}:
      Vec.qvec_eq_trans(ZZ.vec_kron(Vec.list_append(B.Q, Vec.qvec_scale(a, v), ZZ.vec_kron(us, v)), w), Vec.list_append(B.Q, ZZ.vec_kron(Vec.qvec_scale(a, v), w), ZZ.vec_kron(ZZ.vec_kron(us, v), w)),
        Vec.list_append(B.Q, Vec.qvec_scale(a, ZZ.vec_kron(v, w)), ZZ.vec_kron(us, ZZ.vec_kron(v, w))),
        Vec.qvec_eq_of_eq(ZZ.vec_kron(Vec.list_append(B.Q, Vec.qvec_scale(a, v), ZZ.vec_kron(us, v)), w), Vec.list_append(B.Q, ZZ.vec_kron(Vec.qvec_scale(a, v), w), ZZ.vec_kron(ZZ.vec_kron(us, v), w)), vec_kron_append_l(Vec.qvec_scale(a, v), ZZ.vec_kron(us, v), w)),
        ZZ.qvec_eq_append(ZZ.vec_kron(Vec.qvec_scale(a, v), w), Vec.qvec_scale(a, ZZ.vec_kron(v, w)), ZZ.vec_kron(ZZ.vec_kron(us, v), w), ZZ.vec_kron(us, ZZ.vec_kron(v, w)), vec_kron_scale_l(a, v, w), vec_kron_assoc(us, v, w)))
def mat_vec_scale_mat(+c: B.Q, +M: Vec.QMat(), +v: Vec.QVec()) -> Vec.qvec_eq(RM.mat_vec(ZZ.mat_scale(c, M), v), Vec.qvec_scale(c, RM.mat_vec(M, v))):
  match M:
    case Nil{}: Unit{}
    case Con{+row, +rest}: B.AndIntro{Vec.qdot_scale_l(c, row, v), mat_vec_scale_mat(c, rest, v)}
def mat_kron_ones_rect(+rA: Nat, +cA: Nat, +rB: Nat, +cB: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), +hA: Mat.mat_shape(rA, cA, A), +hB: Mat.mat_shape(rB, cB, Bm),
  hA1: Vec.qvec_eq(RM.mat_vec(A, RM.vec_ones(cA)), RM.vec_ones(rA)), hB1: Vec.qvec_eq(RM.mat_vec(Bm, RM.vec_ones(cB)), RM.vec_ones(rB))) ->
  Vec.qvec_eq(RM.mat_vec(ZZ.mat_kron(A, Bm), RM.vec_ones(N.nat_mul(cA, cB))), RM.vec_ones(N.nat_mul(rA, rB))):
  +K = ZZ.mat_kron(A, Bm); +ocA = RM.vec_ones(cA); +ocB = RM.vec_ones(cB)
  Vec.qvec_eq_t3(RM.mat_vec(K, RM.vec_ones(N.nat_mul(cA, cB))), RM.mat_vec(K, ZZ.vec_kron(ocA, ocB)), ZZ.vec_kron(RM.mat_vec(A, ocA), RM.mat_vec(Bm, ocB)), RM.vec_ones(N.nat_mul(rA, rB)),
    RM.mat_vec_congr(K, K, RM.vec_ones(N.nat_mul(cA, cB)), ZZ.vec_kron(ocA, ocB), Mat.mat_eq_refl(K), Vec.qvec_eq_sym(ZZ.vec_kron(ocA, ocB), RM.vec_ones(N.nat_mul(cA, cB)), vec_kron_ones(cA, cB))),
    ZZ.mat_vec_kron(cA, cB, A, Bm, ocA, ocB, ZZ.shape_all(rA, cA, A, hA), ZZ.shape_all(rB, cB, Bm, hB), RM.vec_ones_len(cA), RM.vec_ones_len(cB)),
    Vec.qvec_eq_trans(ZZ.vec_kron(RM.mat_vec(A, ocA), RM.mat_vec(Bm, ocB)), ZZ.vec_kron(RM.vec_ones(rA), RM.vec_ones(rB)), RM.vec_ones(N.nat_mul(rA, rB)), ZZ.vec_kron_congr(RM.mat_vec(A, ocA), RM.vec_ones(rA), RM.mat_vec(Bm, ocB), RM.vec_ones(rB), hA1, hB1), vec_kron_ones(rA, rB)))

def mat_mul_row_congr_l(+r1: Vec.QVec(), +r2: Vec.QVec(), +Bt: Vec.QMat(), +hr: Vec.qvec_eq(r1, r2)) -> Vec.qvec_eq(Mat.mat_mul_row(r1, Bt), Mat.mat_mul_row(r2, Bt)):
  match Bt:
    case Nil{}: Unit{}
    case Con{+c, +t}: B.AndIntro{Vec.qdot_congr(r1, r2, c, c, hr, Vec.qvec_eq_refl(c)), mat_mul_row_congr_l(r1, r2, t, hr)}
def mat_mul_t_congr_l(+A1: Vec.QMat(), +A2: Vec.QMat(), +Bt: Vec.QMat(), hA: Mat.mat_eq(A1, A2)) -> Mat.mat_eq(Mat.mat_mul_t(A1, Bt), Mat.mat_mul_t(A2, Bt)):
  match A1 A2 hA:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Mat.mat_eq(Nil{}, Mat.mat_mul_t(A2, Bt)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(Mat.mat_eq(Mat.mat_mul_t(A1, Bt), Nil{}), e)
    case Con{+r1, +t1} Con{+r2, +t2} B.AndIntro{hr, ht}: B.AndIntro{mat_mul_row_congr_l(r1, r2, Bt, hr), mat_mul_t_congr_l(t1, t2, Bt, ht)}

# Rank-1 tensor extensionality: `A (u (x) v) == B (u (x) v)` for all `u, v` implies `A == B`!
def mat_mul_t_kron_row_eq(~E: Data, ~a: @+e: E -> Nat, ~b: @+e: E -> Nat, ~A: @+e: E -> Vec.QMat(), ~Bm: @+e: E -> Vec.QMat(),
  ~hf: @+e: E -> @+u: Vec.QVec() -> @+v: Vec.QVec() -> {RM.vec_len(u) == a(e) : Nat} -> {RM.vec_len(v) == b(e) : Nat} -> Vec.qvec_eq(RM.mat_vec(A(e), ZZ.vec_kron(u, v)), RM.mat_vec(Bm(e), ZZ.vec_kron(u, v))),
  +e: E, +rA: Vec.QVec(), +hrA: {RM.vec_len(rA) == a(e) : Nat}, +rowsB: Vec.QMat(), hB: Vec.AllLen(b(e), rowsB)) ->
  Mat.mat_eq(Mat.mat_mul_t(ZZ.mat_kron_row(rA, rowsB), A(e)), Mat.mat_mul_t(ZZ.mat_kron_row(rA, rowsB), Bm(e))):
  match rowsB hB:
    case Nil{} _: Unit{}
    case Con{+rB, +tB} B.AndIntro{hrB, htB}:
      +k = ZZ.vec_kron(rA, rB)
      B.AndIntro{Vec.qvec_eq_t3(Mat.mat_mul_row(k, A(e)), RM.mat_vec(A(e), k), RM.mat_vec(Bm(e), k), Mat.mat_mul_row(k, Bm(e)),
        RM.mat_mul_row_eq_mat_vec(k, A(e)), hf(e, rA, rB, hrA, hrB), Vec.qvec_eq_sym(Mat.mat_mul_row(k, Bm(e)), RM.mat_vec(Bm(e), k), RM.mat_mul_row_eq_mat_vec(k, Bm(e)))),
        mat_mul_t_kron_row_eq(~E, ~a, ~b, ~A, ~Bm, ~hf, e, rA, hrA, tB, htB)}
def mat_mul_t_kron_eq(~E: Data, ~a: @+e: E -> Nat, ~b: @+e: E -> Nat, ~A: @+e: E -> Vec.QMat(), ~Bm: @+e: E -> Vec.QMat(),
  ~hf: @+e: E -> @+u: Vec.QVec() -> @+v: Vec.QVec() -> {RM.vec_len(u) == a(e) : Nat} -> {RM.vec_len(v) == b(e) : Nat} -> Vec.qvec_eq(RM.mat_vec(A(e), ZZ.vec_kron(u, v)), RM.mat_vec(Bm(e), ZZ.vec_kron(u, v))),
  +e: E, +rowsA: Vec.QMat(), hA: Vec.AllLen(a(e), rowsA), +rowsB: Vec.QMat(), +hB: Vec.AllLen(b(e), rowsB)) ->
  Mat.mat_eq(Mat.mat_mul_t(ZZ.mat_kron(rowsA, rowsB), A(e)), Mat.mat_mul_t(ZZ.mat_kron(rowsA, rowsB), Bm(e))):
  match rowsA hA:
    case Nil{} _: Unit{}
    case Con{+rA, +tA} B.AndIntro{hrA, htA}:
      +K1 = ZZ.mat_kron_row(rA, rowsB); +K2 = ZZ.mat_kron(tA, rowsB)
      Mat.mat_eq_trans(Mat.mat_mul_t(Vec.list_append(Vec.QVec(), K1, K2), A(e)), Vec.list_append(Vec.QVec(), Mat.mat_mul_t(K1, A(e)), Mat.mat_mul_t(K2, A(e))), Mat.mat_mul_t(Vec.list_append(Vec.QVec(), K1, K2), Bm(e)),
        Mat.mat_eq_of_eq(Mat.mat_mul_t(Vec.list_append(Vec.QVec(), K1, K2), A(e)), Vec.list_append(Vec.QVec(), Mat.mat_mul_t(K1, A(e)), Mat.mat_mul_t(K2, A(e))), ZZ.mat_mul_t_append(K1, K2, A(e))),
        Mat.mat_eq_trans(Vec.list_append(Vec.QVec(), Mat.mat_mul_t(K1, A(e)), Mat.mat_mul_t(K2, A(e))), Vec.list_append(Vec.QVec(), Mat.mat_mul_t(K1, Bm(e)), Mat.mat_mul_t(K2, Bm(e))), Mat.mat_mul_t(Vec.list_append(Vec.QVec(), K1, K2), Bm(e)),
          ZZ.mat_eq_append(Mat.mat_mul_t(K1, A(e)), Mat.mat_mul_t(K1, Bm(e)), Mat.mat_mul_t(K2, A(e)), Mat.mat_mul_t(K2, Bm(e)),
            mat_mul_t_kron_row_eq(~E, ~a, ~b, ~A, ~Bm, ~hf, e, rA, hrA, rowsB, hB), mat_mul_t_kron_eq(~E, ~a, ~b, ~A, ~Bm, ~hf, e, tA, htA, rowsB, hB)),
          Mat.mat_eq_of_eq(Vec.list_append(Vec.QVec(), Mat.mat_mul_t(K1, Bm(e)), Mat.mat_mul_t(K2, Bm(e))), Mat.mat_mul_t(Vec.list_append(Vec.QVec(), K1, K2), Bm(e)), Equal.sym(Vec.QMat(), Mat.mat_mul_t(Vec.list_append(Vec.QVec(), K1, K2), Bm(e)), Vec.list_append(Vec.QVec(), Mat.mat_mul_t(K1, Bm(e)), Mat.mat_mul_t(K2, Bm(e))), ZZ.mat_mul_t_append(K1, K2, Bm(e))))))
def mat_eq_of_kron_vec(~E: Data, ~r: @+e: E -> Nat, ~a: @+e: E -> Nat, ~b: @+e: E -> Nat, ~A: @+e: E -> Vec.QMat(), ~Bm: @+e: E -> Vec.QMat(),
  ~hf: @+e: E -> @+u: Vec.QVec() -> @+v: Vec.QVec() -> {RM.vec_len(u) == a(e) : Nat} -> {RM.vec_len(v) == b(e) : Nat} -> Vec.qvec_eq(RM.mat_vec(A(e), ZZ.vec_kron(u, v)), RM.mat_vec(Bm(e), ZZ.vec_kron(u, v))),
  +e: E, +hA: Mat.mat_shape(r(e), N.nat_mul(a(e), b(e)), A(e)), +hB: Mat.mat_shape(r(e), N.nat_mul(a(e), b(e)), Bm(e))) -> Mat.mat_eq(A(e), Bm(e)):
  +rr = r(e); +aa = a(e); +bb = b(e); +ab = N.nat_mul(aa, bb); +Ae = A(e); +Be = Bm(e); +Ia = Mat.mat_id(aa); +Ib = Mat.mat_id(bb); +Iab = Mat.mat_id(ab); +K = ZZ.mat_kron(Ia, Ib)
  +At = Mat.mat_transpose(ab, Ae); +Bt = Mat.mat_transpose(ab, Be)
  +hA1 = Mat.mat_eq_trans(At, Mat.mat_mul_t(Iab, Ae), Mat.mat_mul_t(K, Ae),
    Mat.mat_eq_trans(At, Mat.mat_mul(rr, Iab, At), Mat.mat_mul_t(Iab, Ae), Mat.mat_eq_sym(Mat.mat_mul(rr, Iab, At), At, RM.mat_mul_id_l(ab, rr, At, Mat.mat_shape_transpose(rr, ab, Ae, hA))),
      Mat.mat_eq_of_eq(Mat.mat_mul(rr, Iab, At), Mat.mat_mul_t(Iab, Ae), Equal.cong(Vec.QMat(), Vec.QMat(), s => Mat.mat_mul_t(Iab, s), Mat.mat_transpose(rr, At), Ae, Mat.mat_transpose_involutive_eq(rr, ab, Ae, hA)))),
    mat_mul_t_congr_l(Iab, K, Ae, Mat.mat_eq_sym(K, Iab, ZZ.mat_kron_id(aa, bb))))
  +hB1 = Mat.mat_eq_trans(Mat.mat_mul_t(K, Be), Mat.mat_mul_t(Iab, Be), Bt, mat_mul_t_congr_l(K, Iab, Be, ZZ.mat_kron_id(aa, bb)),
    Mat.mat_eq_trans(Mat.mat_mul_t(Iab, Be), Mat.mat_mul(rr, Iab, Bt), Bt,
      Mat.mat_eq_of_eq(Mat.mat_mul_t(Iab, Be), Mat.mat_mul(rr, Iab, Bt), Equal.cong(Vec.QMat(), Vec.QMat(), s => Mat.mat_mul_t(Iab, s), Be, Mat.mat_transpose(rr, Bt), Equal.sym(Vec.QMat(), Mat.mat_transpose(rr, Bt), Be, Mat.mat_transpose_involutive_eq(rr, ab, Be, hB)))),
      RM.mat_mul_id_l(ab, rr, Bt, Mat.mat_shape_transpose(rr, ab, Be, hB))))
  +ht = Mat.mat_eq_trans(At, Mat.mat_mul_t(K, Ae), Bt, hA1, Mat.mat_eq_trans(Mat.mat_mul_t(K, Ae), Mat.mat_mul_t(K, Be), Bt,
    mat_mul_t_kron_eq(~E, ~a, ~b, ~A, ~Bm, ~hf, e, Ia, ZZ.shape_all(aa, aa, Ia, Mat.mat_shape_id(aa)), Ib, ZZ.shape_all(bb, bb, Ib, Mat.mat_shape_id(bb))), hB1))
  Mat.mat_eq_trans(Ae, Mat.mat_transpose(rr, At), Be, Mat.mat_eq_sym(Mat.mat_transpose(rr, At), Ae, Mat.mat_transpose_involutive(rr, ab, Ae, hA)),
    Mat.mat_eq_trans(Mat.mat_transpose(rr, At), Mat.mat_transpose(rr, Bt), Be, Mat.mat_transpose_congr(rr, At, Bt, ht), Mat.mat_transpose_involutive(rr, ab, Be, hB)))
def qvec_eq_of_kron_qdot(~E: Data, ~a: @+e: E -> Nat, ~b: @+e: E -> Nat, ~x: @+e: E -> Vec.QVec(), ~y: @+e: E -> Vec.QVec(),
  ~hd: @+e: E -> @+u: Vec.QVec() -> @+v: Vec.QVec() -> {RM.vec_len(u) == a(e) : Nat} -> {RM.vec_len(v) == b(e) : Nat} -> B.Q.eq(Vec.qdot(ZZ.vec_kron(u, v), x(e)), Vec.qdot(ZZ.vec_kron(u, v), y(e))),
  +e: E, +hx: {RM.vec_len(x(e)) == N.nat_mul(a(e), b(e)) : Nat}, +hy: {RM.vec_len(y(e)) == N.nat_mul(a(e), b(e)) : Nat}) -> Vec.qvec_eq(x(e), y(e)):
  B.PAnd.fst(&2, &2, Vec.qvec_eq(x(e), y(e)), Unit, mat_eq_of_kron_vec(~E, ~(_ => 1n), ~a, ~b, ~(+z => Con{x(z), Nil{}}), ~(+z => Con{y(z), Nil{}}),
    ~(+z => +u => +v => +hu => +hv => B.AndIntro{B.Q.eq_t3(Vec.qdot(x(z), ZZ.vec_kron(u, v)), Vec.qdot(ZZ.vec_kron(u, v), x(z)), Vec.qdot(ZZ.vec_kron(u, v), y(z)), Vec.qdot(y(z), ZZ.vec_kron(u, v)),
      Vec.qdot_comm(x(z), ZZ.vec_kron(u, v)), hd(z, u, v, hu, hv), Vec.qdot_comm(ZZ.vec_kron(u, v), y(z))), Unit{}}), e, B.AndIntro{{==}, B.AndIntro{hx, Unit{}}}, B.AndIntro{{==}, B.AndIntro{hy, Unit{}}}))

# --- 1. Rectangular Commutation Matrix `rect_swap(r, c) : (c*r) x (r*c)` (reusing `ZZ.mat_swap_rect`) ---

def rect_swap(+r: Nat, +c: Nat) -> Vec.QMat(): ZZ.mat_swap_rect(r, c, c, 0n)
def rect_swap_shape(+r: Nat, +c: Nat) -> Mat.mat_shape(N.nat_mul(c, r), N.nat_mul(r, c), rect_swap(r, c)): ZZ.mat_swap_rect_shape(r, c, c, 0n)
def rect_swap_adjoint(+r: Nat, +c: Nat, +u: Vec.QVec(), +v: Vec.QVec(), +hu: {RM.vec_len(u) == N.nat_mul(c, r) : Nat}, +hv: {RM.vec_len(v) == N.nat_mul(r, c) : Nat}) ->
  B.Q.eq(Vec.qdot(u, RM.mat_vec(rect_swap(r, c), v)), Vec.qdot(RM.mat_vec(rect_swap(c, r), u), v)):
  +S = rect_swap(r, c); +Sr = rect_swap(c, r); +A = ZZ.vec_unflatten(c, r, u); +Bm = ZZ.vec_unflatten(r, c, v)
  +hA = ZZ.vec_unflatten_shape(c, r, u, hu); +hB = ZZ.vec_unflatten_shape(r, c, v, hv); +At = Mat.mat_transpose(r, A); +Bt = Mat.mat_transpose(c, Bm)
  +hAt = Mat.mat_shape_transpose(c, r, A, hA); +hBt = Mat.mat_shape_transpose(r, c, Bm, hB); +fA = Mat.mat_flatten(A); +fB = Mat.mat_flatten(Bm)
  +hABt = Equal.trans(Nat, Vec.list_len(Vec.QVec(), A), c, Vec.list_len(Vec.QVec(), Bt), ZZ.shape_rows(c, r, A, hA), Equal.sym(Nat, Vec.list_len(Vec.QVec(), Bt), c, ZZ.shape_rows(c, r, Bt, hBt)))
  +hAtB = Equal.trans(Nat, Vec.list_len(Vec.QVec(), At), r, Vec.list_len(Vec.QVec(), Bm), ZZ.shape_rows(r, c, At, hAt), Equal.sym(Nat, Vec.list_len(Vec.QVec(), Bm), r, ZZ.shape_rows(r, c, Bm, hB)))
  +hmd = B.Q.eq_t3(Vec.qdot(fA, Mat.mat_flatten(Bt)), Mat.mat_dot(A, Bt), Mat.mat_dot(At, Bm), Vec.qdot(Mat.mat_flatten(At), fB),
    B.Q.eq_sym(Mat.mat_dot(A, Bt), Vec.qdot(fA, Mat.mat_flatten(Bt)), Mat.mat_dot_eq_qdot_flatten(r, A, Bt, hABt, ZZ.shape_all(c, r, A, hA), ZZ.shape_all(c, r, Bt, hBt))),
    B.Eq.subst(Vec.QMat(), t => B.Q.eq(Mat.mat_dot(A, Bt), Mat.mat_dot(At, t)), Mat.mat_transpose(r, Bt), Bm, Mat.mat_transpose_involutive_eq(r, c, Bm, hB),
      B.Q.eq_sym(Mat.mat_dot(At, Mat.mat_transpose(r, Bt)), Mat.mat_dot(A, Bt), Mat.mat_dot_transpose(r, A, Bt, hABt, ZZ.shape_all(c, r, A, hA), ZZ.shape_all(c, r, Bt, hBt)))),
    Mat.mat_dot_eq_qdot_flatten(c, At, Bm, hAtB, ZZ.shape_all(r, c, At, hAt), ZZ.shape_all(r, c, Bm, hB)))
  +hmid = B.Q.eq_t3(Vec.qdot(fA, RM.mat_vec(S, fB)), Vec.qdot(fA, Mat.mat_flatten(Bt)), Vec.qdot(Mat.mat_flatten(At), fB), Vec.qdot(RM.mat_vec(Sr, fA), fB),
    Vec.qdot_congr(fA, fA, RM.mat_vec(S, fB), Mat.mat_flatten(Bt), Vec.qvec_eq_refl(fA), ZZ.mat_vec_swap_rect_flatten(r, c, Bm, hB)), hmd,
    Vec.qdot_congr(Mat.mat_flatten(At), RM.mat_vec(Sr, fA), fB, fB, Vec.qvec_eq_sym(RM.mat_vec(Sr, fA), Mat.mat_flatten(At), ZZ.mat_vec_swap_rect_flatten(c, r, A, hA)), Vec.qvec_eq_refl(fB)))
  B.Eq.subst(Vec.QVec(), t => B.Q.eq(Vec.qdot(u, RM.mat_vec(S, t)), Vec.qdot(RM.mat_vec(Sr, u), t)), fB, v, ZZ.mat_flatten_unflatten(r, c, v, hv),
    B.Eq.subst(Vec.QVec(), t => B.Q.eq(Vec.qdot(t, RM.mat_vec(S, fB)), Vec.qdot(RM.mat_vec(Sr, t), fB)), fA, u, ZZ.mat_flatten_unflatten(c, r, u, hu), hmid))
def rect_swap_transpose(+r: Nat, +c: Nat) -> Mat.mat_eq(Mat.mat_transpose(N.nat_mul(r, c), rect_swap(r, c)), rect_swap(c, r)):
  ZZ.mat_eq_of_mat_vec(~Vec.DPair<Nat, Nat>, ~(+p => N.nat_mul(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p))), ~(+p => N.nat_mul(Vec.DPair.snd(Nat, Nat, p), Vec.DPair.fst(Nat, Nat, p))),
    ~(+p => Mat.mat_transpose(N.nat_mul(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p)), rect_swap(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p)))),
    ~(+p => rect_swap(Vec.DPair.snd(Nat, Nat, p), Vec.DPair.fst(Nat, Nat, p))),
    ~(+p => +g => +hg =>
      +a = Vec.DPair.fst(Nat, Nat, p); +b = Vec.DPair.snd(Nat, Nat, p); +ab = N.nat_mul(a, b); +ba = N.nat_mul(b, a); +S = rect_swap(a, b); +hS = rect_swap_shape(a, b)
      +St = Mat.mat_transpose(ab, S); +hSt = Mat.mat_shape_transpose(ba, ab, S, hS); +Sr = rect_swap(b, a); +u = RM.mat_vec(St, g); +v = RM.mat_vec(Sr, g)
      +hu = RM.mat_vec_len(ab, ba, St, g, hSt); +hl = Equal.trans(Nat, RM.vec_len(u), ab, RM.vec_len(v), hu, Equal.sym(Nat, RM.vec_len(v), ab, RM.mat_vec_len(ab, ba, Sr, g, rect_swap_shape(b, a))))
      +df = Vec.qvec_sub(u, v); +hdf = Equal.trans(Nat, RM.vec_len(df), RM.vec_len(u), ab, Vec.qvec_sub_len(u, v, hl), hu)
      ZZ.qvec_eq_of_qdot(u, v, hl, B.Q.eq_t3(Vec.qdot(df, u), Vec.qdot(RM.mat_vec(Mat.mat_transpose(ba, St), df), g), Vec.qdot(RM.mat_vec(S, df), g), Vec.qdot(df, v),
        RM.mat_vec_adjoint(ab, ba, St, df, g, hSt, hdf, hg),
        Vec.qdot_congr(RM.mat_vec(Mat.mat_transpose(ba, St), df), RM.mat_vec(S, df), g, g, RM.mat_vec_congr(Mat.mat_transpose(ba, St), S, df, df, Mat.mat_transpose_involutive(ba, ab, S, hS), Vec.qvec_eq_refl(df)), Vec.qvec_eq_refl(g)),
        B.Q.eq_t3(Vec.qdot(RM.mat_vec(S, df), g), Vec.qdot(g, RM.mat_vec(S, df)), Vec.qdot(RM.mat_vec(Sr, g), df), Vec.qdot(df, v), Vec.qdot_comm(RM.mat_vec(S, df), g), rect_swap_adjoint(a, b, g, df, hg, hdf), Vec.qdot_comm(v, df))))),
    Vec.MkDPair{r, c}, Mat.mat_shape_transpose(N.nat_mul(c, r), N.nat_mul(r, c), rect_swap(r, c), rect_swap_shape(r, c)), rect_swap_shape(c, r))
def rect_swap_mul_inv(+r: Nat, +c: Nat) -> Mat.mat_eq(Mat.mat_mul(N.nat_mul(r, c), rect_swap(c, r), rect_swap(r, c)), Mat.mat_id(N.nat_mul(r, c))):
  ZZ.mat_eq_of_mat_vec(~Vec.DPair<Nat, Nat>, ~(+p => N.nat_mul(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p))), ~(+p => N.nat_mul(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p))),
    ~(+p => Mat.mat_mul(N.nat_mul(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p)), rect_swap(Vec.DPair.snd(Nat, Nat, p), Vec.DPair.fst(Nat, Nat, p)), rect_swap(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p)))),
    ~(+p => Mat.mat_id(N.nat_mul(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p)))),
    ~(+p => +x => +hx =>
      +a = Vec.DPair.fst(Nat, Nat, p); +b = Vec.DPair.snd(Nat, Nat, p); +ab = N.nat_mul(a, b); +ba = N.nat_mul(b, a); +S = rect_swap(a, b); +Sr = rect_swap(b, a)
      +M = ZZ.vec_unflatten(a, b, x); +hM = ZZ.vec_unflatten_shape(a, b, x, hx); +Mt = Mat.mat_transpose(b, M)
      +h1 = Vec.qvec_eq_t3(RM.mat_vec(Sr, RM.mat_vec(S, Mat.mat_flatten(M))), RM.mat_vec(Sr, Mat.mat_flatten(Mt)), Mat.mat_flatten(Mat.mat_transpose(a, Mt)), Mat.mat_flatten(M),
        RM.mat_vec_congr(Sr, Sr, RM.mat_vec(S, Mat.mat_flatten(M)), Mat.mat_flatten(Mt), Mat.mat_eq_refl(Sr), ZZ.mat_vec_swap_rect_flatten(a, b, M, hM)), ZZ.mat_vec_swap_rect_flatten(b, a, Mt, Mat.mat_shape_transpose(a, b, M, hM)),
        Vec.qvec_eq_of_eq(Mat.mat_flatten(Mat.mat_transpose(a, Mt)), Mat.mat_flatten(M), Equal.cong(Vec.QMat(), Vec.QVec(), Mat.mat_flatten, Mat.mat_transpose(a, Mt), M, Mat.mat_transpose_involutive_eq(a, b, M, hM))))
      Vec.qvec_eq_t3(RM.mat_vec(Mat.mat_mul(ab, Sr, S), x), RM.mat_vec(Sr, RM.mat_vec(S, x)), x, RM.mat_vec(Mat.mat_id(ab), x), RM.mat_vec_mul_assoc(ab, ba, ab, Sr, S, x, rect_swap_shape(b, a), rect_swap_shape(a, b), hx),
        B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.mat_vec(Sr, RM.mat_vec(S, t)), t), Mat.mat_flatten(M), x, ZZ.mat_flatten_unflatten(a, b, x, hx), h1), Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_id(ab), x), x, RM.mat_vec_id(ab, x, hx)))),
    Vec.MkDPair{r, c}, Mat.mat_shape_mul(N.nat_mul(r, c), N.nat_mul(c, r), N.nat_mul(r, c), rect_swap(c, r), rect_swap(r, c), rect_swap_shape(c, r), rect_swap_shape(r, c)), Mat.mat_shape_id(N.nat_mul(r, c)))
def rect_swap_kron(+r: Nat, +c: Nat, +u: Vec.QVec(), +v: Vec.QVec(), +hu: {RM.vec_len(u) == r : Nat}, +hv: {RM.vec_len(v) == c : Nat}) -> Vec.qvec_eq(RM.mat_vec(rect_swap(r, c), ZZ.vec_kron(u, v)), ZZ.vec_kron(v, u)):
  +M = ZZ.mat_kron_col(u, Con{v, Nil{}})
  +hM = {B.AndIntro{N.nat_eq_t3(Vec.list_len(Vec.QVec(), M), N.nat_mul(RM.vec_len(u), 1n), RM.vec_len(u), r, ZZ.mat_kron_col_len(u, Con{v, Nil{}}), N.nat_mul_one_r(RM.vec_len(u)), hu), ZZ.mat_kron_col_all_len(c, u, Con{v, Nil{}}, B.AndIntro{hv, Unit{}})} : Mat.mat_shape(r, c, M)}
  Vec.qvec_eq_t3(RM.mat_vec(rect_swap(r, c), ZZ.vec_kron(u, v)), Mat.mat_flatten(Mat.mat_transpose(c, M)), Mat.mat_flatten(ZZ.mat_kron_row(u, Mat.mat_transpose(c, Con{v, Nil{}}))), ZZ.vec_kron(v, u),
    B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.mat_vec(rect_swap(r, c), t), Mat.mat_flatten(Mat.mat_transpose(c, M))), Mat.mat_flatten(M), ZZ.vec_kron(u, v), ZZ.mat_flatten_kron_col_row(u, v), ZZ.mat_vec_swap_rect_flatten(r, c, M, hM)),
    Vec.qvec_eq_of_eq(Mat.mat_flatten(Mat.mat_transpose(c, M)), Mat.mat_flatten(ZZ.mat_kron_row(u, Mat.mat_transpose(c, Con{v, Nil{}}))), Equal.cong(Vec.QMat(), Vec.QVec(), Mat.mat_flatten, Mat.mat_transpose(c, M), ZZ.mat_kron_row(u, Mat.mat_transpose(c, Con{v, Nil{}})), ZZ.mat_transpose_kron_col(c, u, Con{v, Nil{}}, B.AndIntro{hv, Unit{}}))),
    ZZ.mat_flatten_kron_row_col_t(c, u, v, hv))
def rect_swap_ones(+r: Nat, +c: Nat) -> Vec.qvec_eq(RM.mat_vec(rect_swap(r, c), RM.vec_ones(N.nat_mul(r, c))), RM.vec_ones(N.nat_mul(c, r))):
  +or = RM.vec_ones(r); +oc = RM.vec_ones(c); +orc = RM.vec_ones(N.nat_mul(r, c))
  Vec.qvec_eq_t3(RM.mat_vec(rect_swap(r, c), orc), RM.mat_vec(rect_swap(r, c), ZZ.vec_kron(or, oc)), ZZ.vec_kron(oc, or), RM.vec_ones(N.nat_mul(c, r)),
    RM.mat_vec_congr(rect_swap(r, c), rect_swap(r, c), orc, ZZ.vec_kron(or, oc), Mat.mat_eq_refl(rect_swap(r, c)), Vec.qvec_eq_sym(ZZ.vec_kron(or, oc), orc, vec_kron_ones(r, c))),
    rect_swap_kron(r, c, or, oc, RM.vec_ones_len(r), RM.vec_ones_len(c)), vec_kron_ones(c, r))
def rect_swap_norm_sq(+r: Nat, +c: Nat, +x: Vec.QVec(), +hx: {RM.vec_len(x) == N.nat_mul(r, c) : Nat}) -> B.Q.eq(RM.norm_sq(RM.mat_vec(rect_swap(r, c), x)), RM.norm_sq(x)):
  +S = rect_swap(r, c); +Sr = rect_swap(c, r); +rc = N.nat_mul(r, c); +cr = N.nat_mul(c, r); +Sx = RM.mat_vec(S, x)
  B.Q.eq_trans(RM.norm_sq(Sx), Vec.qdot(RM.mat_vec(Sr, Sx), x), RM.norm_sq(x), rect_swap_adjoint(r, c, Sx, x, RM.mat_vec_len(cr, rc, S, x, rect_swap_shape(r, c)), hx),
    Vec.qdot_congr(RM.mat_vec(Sr, Sx), x, x, x, Vec.qvec_eq_t3(RM.mat_vec(Sr, Sx), RM.mat_vec(Mat.mat_mul(rc, Sr, S), x), RM.mat_vec(Mat.mat_id(rc), x), x,
      Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_mul(rc, Sr, S), x), RM.mat_vec(Sr, Sx), RM.mat_vec_mul_assoc(rc, cr, rc, Sr, S, x, rect_swap_shape(c, r), rect_swap_shape(r, c), hx)),
      RM.mat_vec_congr(Mat.mat_mul(rc, Sr, S), Mat.mat_id(rc), x, x, rect_swap_mul_inv(r, c), Vec.qvec_eq_refl(x)), RM.mat_vec_id(rc, x, hx)), Vec.qvec_eq_refl(x)))

# --- 2. Orthogonal Conjugation & Tensor Interleave `P` / `Q` ---

type OrthConj is Data:
  MkOrthConj{m: Nat, n: Nat, P: Vec.QMat(), Q: Vec.QMat(), M: Vec.QMat(), hP: Mat.mat_shape(m, n, P), hQ: Mat.mat_shape(n, m, Q), hM: Mat.mat_shape(m, m, M),
    hPtQ: Mat.mat_eq(Mat.mat_transpose(n, P), Q), hMs: Mat.mat_eq(Mat.mat_transpose(m, M), M), hPQ: Mat.mat_eq(Mat.mat_mul(m, P, Q), Mat.mat_id(m)), hQP: Mat.mat_eq(Mat.mat_mul(n, Q, P), Mat.mat_id(n)), hMi: Mat.mat_eq(Mat.mat_mul(m, M, M), Mat.mat_id(m))}
def OrthConj.n(+e: OrthConj) -> Nat: MkOrthConj{_, n, _, _, _, _, _, _, _, _, _, _, _} = e; n
def OrthConj.A(+e: OrthConj) -> Vec.QMat(): MkOrthConj{_, +n, +P, +Q, +M, _, _, _, _, _, _, _, _} = e; Mat.mat_mul(n, Q, Mat.mat_mul(n, M, P))
def OrthConj.hA(+e: OrthConj) -> Mat.mat_shape(OrthConj.n(e), OrthConj.n(e), OrthConj.A(e)):
  MkOrthConj{+m, +n, +P, +Q, +M, +hP, +hQ, +hM, _, _, _, _, _} = e; Mat.mat_shape_mul(n, m, n, Q, Mat.mat_mul(n, M, P), hQ, Mat.mat_shape_mul(m, m, n, M, P, hM, hP))
def orth_conj_act(+m: Nat, +n: Nat, +P: Vec.QMat(), +Q: Vec.QMat(), +M: Vec.QMat(), +hP: Mat.mat_shape(m, n, P), +hQ: Mat.mat_shape(n, m, Q), +hM: Mat.mat_shape(m, m, M), +v: Vec.QVec(), +hv: {RM.vec_len(v) == n : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(Mat.mat_mul(n, Q, Mat.mat_mul(n, M, P)), v), RM.mat_vec(Q, RM.mat_vec(M, RM.mat_vec(P, v)))):
  Vec.qvec_eq_trans(RM.mat_vec(Mat.mat_mul(n, Q, Mat.mat_mul(n, M, P)), v), RM.mat_vec(Q, RM.mat_vec(Mat.mat_mul(n, M, P), v)), RM.mat_vec(Q, RM.mat_vec(M, RM.mat_vec(P, v))),
    RM.mat_vec_mul_assoc(n, m, n, Q, Mat.mat_mul(n, M, P), v, hQ, Mat.mat_shape_mul(m, m, n, M, P, hM, hP), hv),
    RM.mat_vec_congr(Q, Q, RM.mat_vec(Mat.mat_mul(n, M, P), v), RM.mat_vec(M, RM.mat_vec(P, v)), Mat.mat_eq_refl(Q), RM.mat_vec_mul_assoc(m, m, n, M, P, v, hM, hP, hv)))
def orth_conj_adj_Q(+m: Nat, +n: Nat, +P: Vec.QMat(), +Q: Vec.QMat(), +hP: Mat.mat_shape(m, n, P), +hPtQ: Mat.mat_eq(Mat.mat_transpose(n, P), Q), +u: Vec.QVec(), +w: Vec.QVec(), +hu: {RM.vec_len(u) == n : Nat}, +hw: {RM.vec_len(w) == m : Nat}) ->
  B.Q.eq(Vec.qdot(u, RM.mat_vec(Q, w)), Vec.qdot(RM.mat_vec(P, u), w)):
  B.Q.eq_t3(Vec.qdot(u, RM.mat_vec(Q, w)), Vec.qdot(u, RM.mat_vec(Mat.mat_transpose(n, P), w)), Vec.qdot(RM.mat_vec(Mat.mat_transpose(n, P), w), u), Vec.qdot(RM.mat_vec(P, u), w),
    Vec.qdot_congr(u, u, RM.mat_vec(Q, w), RM.mat_vec(Mat.mat_transpose(n, P), w), Vec.qvec_eq_refl(u), RM.mat_vec_congr(Q, Mat.mat_transpose(n, P), w, w, Mat.mat_eq_sym(Mat.mat_transpose(n, P), Q, hPtQ), Vec.qvec_eq_refl(w))),
    Vec.qdot_comm(u, RM.mat_vec(Mat.mat_transpose(n, P), w)),
    B.Q.eq_trans(Vec.qdot(RM.mat_vec(Mat.mat_transpose(n, P), w), u), Vec.qdot(w, RM.mat_vec(P, u)), Vec.qdot(RM.mat_vec(P, u), w),
      B.Q.eq_sym(Vec.qdot(w, RM.mat_vec(P, u)), Vec.qdot(RM.mat_vec(Mat.mat_transpose(n, P), w), u), RM.mat_vec_adjoint(m, n, P, w, u, hP, hw, hu)), Vec.qdot_comm(w, RM.mat_vec(P, u))))
def orth_conj_sym.sa(+e: OrthConj, +u: Vec.QVec(), +v: Vec.QVec(), hu: {RM.vec_len(u) == OrthConj.n(e) : Nat}, hv: {RM.vec_len(v) == OrthConj.n(e) : Nat}) -> B.Q.eq(Vec.qdot(u, RM.mat_vec(OrthConj.A(e), v)), Vec.qdot(RM.mat_vec(OrthConj.A(e), u), v)):
  match e hu hv:
    case MkOrthConj{+m, +n, +P, +Q, +M, +hP, +hQ, +hM, +hPtQ, +hMs, _, _, _} +hu1 +hv1:
      +A = Mat.mat_mul(n, Q, Mat.mat_mul(n, M, P)); +Pu = RM.mat_vec(P, u); +Pv = RM.mat_vec(P, v); +MPu = RM.mat_vec(M, Pu); +MPv = RM.mat_vec(M, Pv)
      B.Q.eq_t3(Vec.qdot(u, RM.mat_vec(A, v)), Vec.qdot(u, RM.mat_vec(Q, MPv)), Vec.qdot(RM.mat_vec(Q, MPu), v), Vec.qdot(RM.mat_vec(A, u), v),
        Vec.qdot_congr(u, u, RM.mat_vec(A, v), RM.mat_vec(Q, MPv), Vec.qvec_eq_refl(u), orth_conj_act(m, n, P, Q, M, hP, hQ, hM, v, hv1)),
        B.Q.eq_t3(Vec.qdot(u, RM.mat_vec(Q, MPv)), Vec.qdot(Pu, MPv), Vec.qdot(MPu, Pv), Vec.qdot(RM.mat_vec(Q, MPu), v),
          orth_conj_adj_Q(m, n, P, Q, hP, hPtQ, u, MPv, hu1, RM.mat_vec_len(m, m, M, Pv, hM)), ZZ.mat_self_adjoint_of_sym(m, M, hM, hMs, Pu, Pv, RM.mat_vec_len(m, n, P, u, hP), RM.mat_vec_len(m, n, P, v, hP)),
          B.Q.eq_t3(Vec.qdot(MPu, Pv), Vec.qdot(Pv, MPu), Vec.qdot(v, RM.mat_vec(Q, MPu)), Vec.qdot(RM.mat_vec(Q, MPu), v),
            Vec.qdot_comm(MPu, Pv), B.Q.eq_sym(Vec.qdot(v, RM.mat_vec(Q, MPu)), Vec.qdot(Pv, MPu), orth_conj_adj_Q(m, n, P, Q, hP, hPtQ, v, MPu, hv1, RM.mat_vec_len(m, m, M, Pu, hM))), Vec.qdot_comm(v, RM.mat_vec(Q, MPu)))),
        Vec.qdot_congr(RM.mat_vec(Q, MPu), RM.mat_vec(A, u), v, v, Vec.qvec_eq_sym(RM.mat_vec(A, u), RM.mat_vec(Q, MPu), orth_conj_act(m, n, P, Q, M, hP, hQ, hM, u, hu1)), Vec.qvec_eq_refl(v)))
def orth_conj_sym(+e: OrthConj) -> Mat.mat_eq(Mat.mat_transpose(OrthConj.n(e), OrthConj.A(e)), OrthConj.A(e)):
  ZZ.mat_sym_of_self_adjoint(~OrthConj, ~OrthConj.n, ~OrthConj.A, ~OrthConj.hA, ~orth_conj_sym.sa, e)
def orth_conj_inv.iv(+e: OrthConj, +v: Vec.QVec(), hv: {RM.vec_len(v) == OrthConj.n(e) : Nat}) -> Vec.qvec_eq(RM.mat_vec(OrthConj.A(e), RM.mat_vec(OrthConj.A(e), v)), v):
  match e hv:
    case MkOrthConj{+m, +n, +P, +Q, +M, +hP, +hQ, +hM, _, _, +hPQ, +hQP, +hMi} +hv1:
      +A = Mat.mat_mul(n, Q, Mat.mat_mul(n, M, P)); +hA = Mat.mat_shape_mul(n, m, n, Q, Mat.mat_mul(n, M, P), hQ, Mat.mat_shape_mul(m, m, n, M, P, hM, hP))
      +Pv = RM.mat_vec(P, v); +MPv = RM.mat_vec(M, Pv); +QMPv = RM.mat_vec(Q, MPv); +hPv = RM.mat_vec_len(m, n, P, v, hP); +hMPv = RM.mat_vec_len(m, m, M, Pv, hM)
      +hPQx = Vec.qvec_eq_t3(RM.mat_vec(P, QMPv), RM.mat_vec(Mat.mat_mul(m, P, Q), MPv), RM.mat_vec(Mat.mat_id(m), MPv), MPv,
        Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_mul(m, P, Q), MPv), RM.mat_vec(P, QMPv), RM.mat_vec_mul_assoc(m, n, m, P, Q, MPv, hP, hQ, hMPv)), RM.mat_vec_congr(Mat.mat_mul(m, P, Q), Mat.mat_id(m), MPv, MPv, hPQ, Vec.qvec_eq_refl(MPv)), RM.mat_vec_id(m, MPv, hMPv))
      +hQPx = Vec.qvec_eq_t3(RM.mat_vec(Q, Pv), RM.mat_vec(Mat.mat_mul(n, Q, P), v), RM.mat_vec(Mat.mat_id(n), v), v,
        Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_mul(n, Q, P), v), RM.mat_vec(Q, Pv), RM.mat_vec_mul_assoc(n, m, n, Q, P, v, hQ, hP, hv1)), RM.mat_vec_congr(Mat.mat_mul(n, Q, P), Mat.mat_id(n), v, v, hQP, Vec.qvec_eq_refl(v)), RM.mat_vec_id(n, v, hv1))
      Vec.qvec_eq_t3(RM.mat_vec(A, RM.mat_vec(A, v)), RM.mat_vec(Q, RM.mat_vec(M, RM.mat_vec(P, QMPv))), RM.mat_vec(Q, Pv), v,
        Vec.qvec_eq_trans(RM.mat_vec(A, RM.mat_vec(A, v)), RM.mat_vec(Q, RM.mat_vec(M, RM.mat_vec(P, RM.mat_vec(A, v)))), RM.mat_vec(Q, RM.mat_vec(M, RM.mat_vec(P, QMPv))),
          orth_conj_act(m, n, P, Q, M, hP, hQ, hM, RM.mat_vec(A, v), RM.mat_vec_len(n, n, A, v, hA)),
          RM.mat_vec_congr(Q, Q, RM.mat_vec(M, RM.mat_vec(P, RM.mat_vec(A, v))), RM.mat_vec(M, RM.mat_vec(P, QMPv)), Mat.mat_eq_refl(Q),
            RM.mat_vec_congr(M, M, RM.mat_vec(P, RM.mat_vec(A, v)), RM.mat_vec(P, QMPv), Mat.mat_eq_refl(M), RM.mat_vec_congr(P, P, RM.mat_vec(A, v), QMPv, Mat.mat_eq_refl(P), orth_conj_act(m, n, P, Q, M, hP, hQ, hM, v, hv1))))),
        RM.mat_vec_congr(Q, Q, RM.mat_vec(M, RM.mat_vec(P, QMPv)), Pv, Mat.mat_eq_refl(Q),
          Vec.qvec_eq_trans(RM.mat_vec(M, RM.mat_vec(P, QMPv)), RM.mat_vec(M, MPv), Pv, RM.mat_vec_congr(M, M, RM.mat_vec(P, QMPv), MPv, Mat.mat_eq_refl(M), hPQx), ZZ.mat_vec_inv_of_inv(m, M, hM, hMi, Pv, hPv))), hQPx)
def orth_conj_inv(+e: OrthConj) -> Mat.mat_eq(Mat.mat_mul(OrthConj.n(e), OrthConj.A(e), OrthConj.A(e)), Mat.mat_id(OrthConj.n(e))):
  ZZ.mat_inv_of_mat_vec(~OrthConj, ~OrthConj.n, ~OrthConj.A, ~OrthConj.hA, ~orth_conj_inv.iv, e)

def tensor_P(+n1: Nat, +n2: Nat, +d1: Nat, +d2: Nat) -> Vec.QMat(): ZZ.diag_blocks(n1, ZZ.mat_kron(rect_swap(n2, d1), Mat.mat_id(d2)))
def tensor_Q(+n1: Nat, +n2: Nat, +d1: Nat, +d2: Nat) -> Vec.QMat(): ZZ.diag_blocks(n1, ZZ.mat_kron(rect_swap(d1, n2), Mat.mat_id(d2)))
def tensor_P_shape(+n1: Nat, +n2: Nat, +d1: Nat, +d2: Nat) -> Mat.mat_shape(N.nat_mul(N.nat_mul(n1, d1), N.nat_mul(n2, d2)), N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), tensor_P(n1, n2, d1, d2)):
  +K = ZZ.mat_kron(rect_swap(n2, d1), Mat.mat_id(d2)); +h0 = ZZ.mat_kron_shape(n1, n1, N.nat_mul(N.nat_mul(d1, n2), d2), N.nat_mul(N.nat_mul(n2, d1), d2), Mat.mat_id(n1), K, Mat.mat_shape_id(n1), ZZ.mat_kron_shape(N.nat_mul(d1, n2), N.nat_mul(n2, d1), d2, d2, rect_swap(n2, d1), Mat.mat_id(d2), rect_swap_shape(n2, d1), Mat.mat_shape_id(d2)))
  +h1 = B.Eq.subst(Nat, t => Mat.mat_shape(t, N.nat_mul(n1, N.nat_mul(N.nat_mul(n2, d1), d2)), tensor_P(n1, n2, d1, d2)), N.nat_mul(n1, N.nat_mul(N.nat_mul(d1, n2), d2)), N.nat_mul(N.nat_mul(n1, d1), N.nat_mul(n2, d2)), Equal.sym(Nat, N.nat_mul(N.nat_mul(n1, d1), N.nat_mul(n2, d2)), N.nat_mul(n1, N.nat_mul(N.nat_mul(d1, n2), d2)), mul_dim_l(n1, d1, n2, d2)), h0)
  B.Eq.subst(Nat, t => Mat.mat_shape(N.nat_mul(N.nat_mul(n1, d1), N.nat_mul(n2, d2)), t, tensor_P(n1, n2, d1, d2)), N.nat_mul(n1, N.nat_mul(N.nat_mul(n2, d1), d2)), N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), Equal.sym(Nat, N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), N.nat_mul(n1, N.nat_mul(N.nat_mul(n2, d1), d2)), mul_dim_l(n1, n2, d1, d2)), h1)
def tensor_P_transpose(+n1: Nat, +n2: Nat, +d1: Nat, +d2: Nat) -> Mat.mat_eq(Mat.mat_transpose(N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), tensor_P(n1, n2, d1, d2)), tensor_Q(n1, n2, d1, d2)):
  +S = rect_swap(n2, d1); +K = ZZ.mat_kron(S, Mat.mat_id(d2)); +cK = N.nat_mul(N.nat_mul(n2, d1), d2)
  +hK = ZZ.mat_kron_shape(N.nat_mul(d1, n2), N.nat_mul(n2, d1), d2, d2, S, Mat.mat_id(d2), rect_swap_shape(n2, d1), Mat.mat_shape_id(d2))
  +hKt = B.Eq.subst(Vec.QMat(), t => Mat.mat_eq(t, ZZ.mat_kron(rect_swap(d1, n2), Mat.mat_id(d2))), ZZ.mat_kron(Mat.mat_transpose(N.nat_mul(n2, d1), S), Mat.mat_transpose(d2, Mat.mat_id(d2))), Mat.mat_transpose(cK, K),
    Equal.sym(Vec.QMat(), Mat.mat_transpose(cK, K), ZZ.mat_kron(Mat.mat_transpose(N.nat_mul(n2, d1), S), Mat.mat_transpose(d2, Mat.mat_id(d2))), ZZ.mat_kron_transpose(N.nat_mul(n2, d1), d2, S, Mat.mat_id(d2), ZZ.shape_all(N.nat_mul(d1, n2), N.nat_mul(n2, d1), S, rect_swap_shape(n2, d1)), ZZ.shape_all(d2, d2, Mat.mat_id(d2), Mat.mat_shape_id(d2)))),
    ZZ.mat_kron_congr(Mat.mat_transpose(N.nat_mul(n2, d1), S), rect_swap(d1, n2), Mat.mat_transpose(d2, Mat.mat_id(d2)), Mat.mat_id(d2), rect_swap_transpose(n2, d1), ZZ.mat_transpose_id(d2)))
  +h0 = B.Eq.subst(Vec.QMat(), t => Mat.mat_eq(t, tensor_Q(n1, n2, d1, d2)), ZZ.mat_kron(Mat.mat_transpose(n1, Mat.mat_id(n1)), Mat.mat_transpose(cK, K)), Mat.mat_transpose(N.nat_mul(n1, cK), tensor_P(n1, n2, d1, d2)),
    Equal.sym(Vec.QMat(), Mat.mat_transpose(N.nat_mul(n1, cK), tensor_P(n1, n2, d1, d2)), ZZ.mat_kron(Mat.mat_transpose(n1, Mat.mat_id(n1)), Mat.mat_transpose(cK, K)), ZZ.mat_kron_transpose(n1, cK, Mat.mat_id(n1), K, ZZ.shape_all(n1, n1, Mat.mat_id(n1), Mat.mat_shape_id(n1)), ZZ.shape_all(N.nat_mul(N.nat_mul(d1, n2), d2), cK, K, hK))),
    ZZ.mat_kron_congr(Mat.mat_transpose(n1, Mat.mat_id(n1)), Mat.mat_id(n1), Mat.mat_transpose(cK, K), ZZ.mat_kron(rect_swap(d1, n2), Mat.mat_id(d2)), ZZ.mat_transpose_id(n1), hKt))
  B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, tensor_P(n1, n2, d1, d2)), tensor_Q(n1, n2, d1, d2)), N.nat_mul(n1, cK), N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), Equal.sym(Nat, N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), N.nat_mul(n1, cK), mul_dim_l(n1, n2, d1, d2)), h0)
def tensor_QP_inv(+n1: Nat, +n2: Nat, +d1: Nat, +d2: Nat) -> Mat.mat_eq(Mat.mat_mul(N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), tensor_Q(n1, n2, d1, d2), tensor_P(n1, n2, d1, d2)), Mat.mat_id(N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)))):
  +S = rect_swap(n2, d1); +Sr = rect_swap(d1, n2); +I1 = Mat.mat_id(n1); +I2 = Mat.mat_id(d2); +ab = N.nat_mul(n2, d1); +ba = N.nat_mul(d1, n2); +cK = N.nat_mul(ab, d2); +rK = N.nat_mul(ba, d2)
  +K = ZZ.mat_kron(S, I2); +Kr = ZZ.mat_kron(Sr, I2); +hK = ZZ.mat_kron_shape(ba, ab, d2, d2, S, I2, rect_swap_shape(n2, d1), Mat.mat_shape_id(d2)); +hKr = ZZ.mat_kron_shape(ab, ba, d2, d2, Sr, I2, rect_swap_shape(d1, n2), Mat.mat_shape_id(d2))
  +hKK = Mat.mat_eq_trans(Mat.mat_mul(cK, Kr, K), ZZ.mat_kron(Mat.mat_mul(ab, Sr, S), Mat.mat_mul(d2, I2, I2)), Mat.mat_id(cK),
    ZZ.mat_kron_mul(ab, ba, ab, d2, d2, d2, Sr, I2, S, I2, rect_swap_shape(d1, n2), Mat.mat_shape_id(d2), rect_swap_shape(n2, d1), Mat.mat_shape_id(d2)),
    Mat.mat_eq_trans(ZZ.mat_kron(Mat.mat_mul(ab, Sr, S), Mat.mat_mul(d2, I2, I2)), ZZ.mat_kron(Mat.mat_id(ab), I2), Mat.mat_id(cK),
      ZZ.mat_kron_congr(Mat.mat_mul(ab, Sr, S), Mat.mat_id(ab), Mat.mat_mul(d2, I2, I2), I2, rect_swap_mul_inv(n2, d1), RM.mat_mul_id_l(d2, d2, I2, Mat.mat_shape_id(d2))), ZZ.mat_kron_id(ab, d2)))
  +h0 = Mat.mat_eq_trans(Mat.mat_mul(N.nat_mul(n1, cK), tensor_Q(n1, n2, d1, d2), tensor_P(n1, n2, d1, d2)), ZZ.mat_kron(Mat.mat_mul(n1, I1, I1), Mat.mat_mul(cK, Kr, K)), Mat.mat_id(N.nat_mul(n1, cK)),
    ZZ.mat_kron_mul(n1, n1, n1, cK, rK, cK, I1, Kr, I1, K, Mat.mat_shape_id(n1), hKr, Mat.mat_shape_id(n1), hK),
    Mat.mat_eq_trans(ZZ.mat_kron(Mat.mat_mul(n1, I1, I1), Mat.mat_mul(cK, Kr, K)), ZZ.mat_kron(I1, Mat.mat_id(cK)), Mat.mat_id(N.nat_mul(n1, cK)),
      ZZ.mat_kron_congr(Mat.mat_mul(n1, I1, I1), I1, Mat.mat_mul(cK, Kr, K), Mat.mat_id(cK), RM.mat_mul_id_l(n1, n1, I1, Mat.mat_shape_id(n1)), hKK), ZZ.mat_kron_id(n1, cK)))
  B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_mul(t, tensor_Q(n1, n2, d1, d2), tensor_P(n1, n2, d1, d2)), Mat.mat_id(t)), N.nat_mul(n1, cK), N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), Equal.sym(Nat, N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), N.nat_mul(n1, cK), mul_dim_l(n1, n2, d1, d2)), h0)
def tensor_P_ones(+n1: Nat, +n2: Nat, +d1: Nat, +d2: Nat) -> Vec.qvec_eq(RM.mat_vec(tensor_P(n1, n2, d1, d2), RM.vec_ones(N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)))), RM.vec_ones(N.nat_mul(N.nat_mul(n1, d1), N.nat_mul(n2, d2)))):
  +S = rect_swap(n2, d1); +I2 = Mat.mat_id(d2); +ab = N.nat_mul(n2, d1); +ba = N.nat_mul(d1, n2); +cK = N.nat_mul(ab, d2); +rK = N.nat_mul(ba, d2); +K = ZZ.mat_kron(S, I2)
  +hK1 = mat_kron_ones_rect(ba, ab, d2, d2, S, I2, rect_swap_shape(n2, d1), Mat.mat_shape_id(d2), rect_swap_ones(n2, d1), RM.mat_vec_id(d2, RM.vec_ones(d2), RM.vec_ones_len(d2)))
  +h0 = mat_kron_ones_rect(n1, n1, rK, cK, Mat.mat_id(n1), K, Mat.mat_shape_id(n1), ZZ.mat_kron_shape(ba, ab, d2, d2, S, I2, rect_swap_shape(n2, d1), Mat.mat_shape_id(d2)), RM.mat_vec_id(n1, RM.vec_ones(n1), RM.vec_ones_len(n1)), hK1)
  +h1 = B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(tensor_P(n1, n2, d1, d2), RM.vec_ones(t)), RM.vec_ones(N.nat_mul(n1, rK))), N.nat_mul(n1, cK), N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), Equal.sym(Nat, N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), N.nat_mul(n1, cK), mul_dim_l(n1, n2, d1, d2)), h0)
  B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(tensor_P(n1, n2, d1, d2), RM.vec_ones(N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)))), RM.vec_ones(t)), N.nat_mul(n1, rK), N.nat_mul(N.nat_mul(n1, d1), N.nat_mul(n2, d2)), Equal.sym(Nat, N.nat_mul(N.nat_mul(n1, d1), N.nat_mul(n2, d2)), N.nat_mul(n1, rK), mul_dim_l(n1, d1, n2, d2)), h1)
def tensor_P_lift_kron(+n1: Nat, +n2: Nat, +d1: Nat, +d2: Nat, +u: Vec.QVec(), +v: Vec.QVec(), +hu: {RM.vec_len(u) == n1 : Nat}, +hv: {RM.vec_len(v) == n2 : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(tensor_P(n1, n2, d1, d2), RM.vec_lift(N.nat_mul(d1, d2), ZZ.vec_kron(u, v))), ZZ.vec_kron(RM.vec_lift(d1, u), RM.vec_lift(d2, v))):
  +od1 = RM.vec_ones(d1); +od2 = RM.vec_ones(d2); +od12 = RM.vec_ones(N.nat_mul(d1, d2)); +S = rect_swap(n2, d1); +I1 = Mat.mat_id(n1); +I2 = Mat.mat_id(d2); +K = ZZ.mat_kron(S, I2); +P = tensor_P(n1, n2, d1, d2)
  +hpre = Vec.qvec_eq_t3(RM.vec_lift(N.nat_mul(d1, d2), ZZ.vec_kron(u, v)), ZZ.vec_kron(ZZ.vec_kron(u, v), od12), ZZ.vec_kron(ZZ.vec_kron(u, v), ZZ.vec_kron(od1, od2)), ZZ.vec_kron(u, ZZ.vec_kron(ZZ.vec_kron(v, od1), od2)),
    Vec.qvec_eq_sym(ZZ.vec_kron(ZZ.vec_kron(u, v), od12), RM.vec_lift(N.nat_mul(d1, d2), ZZ.vec_kron(u, v)), ZZ.vec_kron_ones_r(ZZ.vec_kron(u, v), N.nat_mul(d1, d2))),
    ZZ.vec_kron_congr(ZZ.vec_kron(u, v), ZZ.vec_kron(u, v), od12, ZZ.vec_kron(od1, od2), Vec.qvec_eq_refl(ZZ.vec_kron(u, v)), Vec.qvec_eq_sym(ZZ.vec_kron(od1, od2), od12, vec_kron_ones(d1, d2))),
    Vec.qvec_eq_trans(ZZ.vec_kron(ZZ.vec_kron(u, v), ZZ.vec_kron(od1, od2)), ZZ.vec_kron(u, ZZ.vec_kron(v, ZZ.vec_kron(od1, od2))), ZZ.vec_kron(u, ZZ.vec_kron(ZZ.vec_kron(v, od1), od2)),
      vec_kron_assoc(u, v, ZZ.vec_kron(od1, od2)), ZZ.vec_kron_congr(u, u, ZZ.vec_kron(v, ZZ.vec_kron(od1, od2)), ZZ.vec_kron(ZZ.vec_kron(v, od1), od2), Vec.qvec_eq_refl(u), Vec.qvec_eq_sym(ZZ.vec_kron(ZZ.vec_kron(v, od1), od2), ZZ.vec_kron(v, ZZ.vec_kron(od1, od2)), vec_kron_assoc(v, od1, od2)))))
  +hKact = Vec.qvec_eq_trans(RM.mat_vec(K, ZZ.vec_kron(ZZ.vec_kron(v, od1), od2)), ZZ.vec_kron(RM.mat_vec(S, ZZ.vec_kron(v, od1)), RM.mat_vec(I2, od2)), ZZ.vec_kron(ZZ.vec_kron(od1, v), od2),
    ZZ.mat_vec_kron(N.nat_mul(n2, d1), d2, S, I2, ZZ.vec_kron(v, od1), od2, ZZ.shape_all(N.nat_mul(d1, n2), N.nat_mul(n2, d1), S, rect_swap_shape(n2, d1)), ZZ.shape_all(d2, d2, I2, Mat.mat_shape_id(d2)), ZZ.vec_kron_len_of(n2, d1, v, od1, hv, RM.vec_ones_len(d1)), RM.vec_ones_len(d2)),
    ZZ.vec_kron_congr(RM.mat_vec(S, ZZ.vec_kron(v, od1)), ZZ.vec_kron(od1, v), RM.mat_vec(I2, od2), od2, rect_swap_kron(n2, d1, v, od1, hv, RM.vec_ones_len(d1)), RM.mat_vec_id(d2, od2, RM.vec_ones_len(d2))))
  +hPact = Vec.qvec_eq_trans(RM.mat_vec(P, ZZ.vec_kron(u, ZZ.vec_kron(ZZ.vec_kron(v, od1), od2))), ZZ.vec_kron(RM.mat_vec(I1, u), RM.mat_vec(K, ZZ.vec_kron(ZZ.vec_kron(v, od1), od2))), ZZ.vec_kron(u, ZZ.vec_kron(ZZ.vec_kron(od1, v), od2)),
    ZZ.mat_vec_kron(n1, N.nat_mul(N.nat_mul(n2, d1), d2), I1, K, u, ZZ.vec_kron(ZZ.vec_kron(v, od1), od2), ZZ.shape_all(n1, n1, I1, Mat.mat_shape_id(n1)), ZZ.shape_all(N.nat_mul(N.nat_mul(d1, n2), d2), N.nat_mul(N.nat_mul(n2, d1), d2), K, ZZ.mat_kron_shape(N.nat_mul(d1, n2), N.nat_mul(n2, d1), d2, d2, S, I2, rect_swap_shape(n2, d1), Mat.mat_shape_id(d2))), hu, ZZ.vec_kron_len_of(N.nat_mul(n2, d1), d2, ZZ.vec_kron(v, od1), od2, ZZ.vec_kron_len_of(n2, d1, v, od1, hv, RM.vec_ones_len(d1)), RM.vec_ones_len(d2))),
    ZZ.vec_kron_congr(RM.mat_vec(I1, u), u, RM.mat_vec(K, ZZ.vec_kron(ZZ.vec_kron(v, od1), od2)), ZZ.vec_kron(ZZ.vec_kron(od1, v), od2), RM.mat_vec_id(n1, u, hu), hKact))
  +hpost = Vec.qvec_eq_t3(ZZ.vec_kron(u, ZZ.vec_kron(ZZ.vec_kron(od1, v), od2)), ZZ.vec_kron(u, ZZ.vec_kron(od1, ZZ.vec_kron(v, od2))), ZZ.vec_kron(ZZ.vec_kron(u, od1), ZZ.vec_kron(v, od2)), ZZ.vec_kron(RM.vec_lift(d1, u), RM.vec_lift(d2, v)),
    ZZ.vec_kron_congr(u, u, ZZ.vec_kron(ZZ.vec_kron(od1, v), od2), ZZ.vec_kron(od1, ZZ.vec_kron(v, od2)), Vec.qvec_eq_refl(u), vec_kron_assoc(od1, v, od2)),
    Vec.qvec_eq_sym(ZZ.vec_kron(ZZ.vec_kron(u, od1), ZZ.vec_kron(v, od2)), ZZ.vec_kron(u, ZZ.vec_kron(od1, ZZ.vec_kron(v, od2))), vec_kron_assoc(u, od1, ZZ.vec_kron(v, od2))),
    ZZ.vec_kron_congr(ZZ.vec_kron(u, od1), RM.vec_lift(d1, u), ZZ.vec_kron(v, od2), RM.vec_lift(d2, v), ZZ.vec_kron_ones_r(u, d1), ZZ.vec_kron_ones_r(v, d2)))
  Vec.qvec_eq_t3(RM.mat_vec(P, RM.vec_lift(N.nat_mul(d1, d2), ZZ.vec_kron(u, v))), RM.mat_vec(P, ZZ.vec_kron(u, ZZ.vec_kron(ZZ.vec_kron(v, od1), od2))), ZZ.vec_kron(u, ZZ.vec_kron(ZZ.vec_kron(od1, v), od2)), ZZ.vec_kron(RM.vec_lift(d1, u), RM.vec_lift(d2, v)),
    RM.mat_vec_congr(P, P, RM.vec_lift(N.nat_mul(d1, d2), ZZ.vec_kron(u, v)), ZZ.vec_kron(u, ZZ.vec_kron(ZZ.vec_kron(v, od1), od2)), Mat.mat_eq_refl(P), hpre), hPact, hpost)

# --- 3. Lift Matrix, Tensor Rotation Map `rot_tensor` & Walk Identity ---

def mat_col_ones(+d: Nat) -> Vec.QMat():
  match d:
    case 0n: Nil{}
    case 1n+d1: Con{Con{B.Q.one(), Nil{}}, mat_col_ones(d1)}
def mat_col_ones_shape(+d: Nat) -> Mat.mat_shape(d, 1n, mat_col_ones(d)):
  match d:
    case 0n: B.AndIntro{{==}, Unit{}}
    case 1n+d1:
      +ih = mat_col_ones_shape(d1)
      B.AndIntro{Equal.cong(Nat, Nat, s => 1n+s, Vec.list_len(Vec.QVec(), mat_col_ones(d1)), d1, ZZ.shape_rows(d1, 1n, mat_col_ones(d1), ih)), B.AndIntro{{==}, ZZ.shape_all(d1, 1n, mat_col_ones(d1), ih)}}
def mat_vec_col_ones(+d: Nat, +a: B.Q) -> Vec.qvec_eq(RM.mat_vec(mat_col_ones(d), Con{a, Nil{}}), RM.vec_const(d, a)):
  match d:
    case 0n: Unit{}
    case 1n+d1: B.AndIntro{B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.one(), a), B.Q.zero()), B.Q.mul(B.Q.one(), a), a, B.Q.add_zero_r(B.Q.mul(B.Q.one(), a)), B.Q.mul_one_l(a)), mat_vec_col_ones(d1, a)}
def mat_lift(+n: Nat, +d: Nat) -> Vec.QMat(): ZZ.diag_blocks(n, mat_col_ones(d))
def mat_lift_shape(+n: Nat, +d: Nat) -> Mat.mat_shape(N.nat_mul(n, d), n, mat_lift(n, d)):
  B.Eq.subst(Nat, t => Mat.mat_shape(N.nat_mul(n, d), t, mat_lift(n, d)), N.nat_mul(n, 1n), n, N.nat_mul_one_r(n), ZZ.mat_kron_shape(n, n, d, 1n, Mat.mat_id(n), mat_col_ones(d), Mat.mat_shape_id(n), mat_col_ones_shape(d)))
def vec_block_apply_col_ones(+n: Nat, +d: Nat, +f: Vec.QVec(), hf: {RM.vec_len(f) == n : Nat}) -> Vec.qvec_eq(ZZ.vec_block_apply(n, 1n, mat_col_ones(d), f), RM.vec_lift(d, f)):
  match n f hf:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, xs} h0: B.Empty.elim(Vec.qvec_eq(Nil{}, RM.vec_lift(d, f)), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+n1 Nil{} h0: B.Empty.elim(Vec.qvec_eq(ZZ.vec_block_apply(1n+n1, 1n, mat_col_ones(d), Nil{}), Nil{}), N.nat_zero_ne_succ(n1, h0))
    case 1n+n1 Con{+a, +xs} h1: ZZ.qvec_eq_append(RM.mat_vec(mat_col_ones(d), Con{a, Nil{}}), RM.vec_const(d, a), ZZ.vec_block_apply(n1, 1n, mat_col_ones(d), xs), RM.vec_lift(d, xs), mat_vec_col_ones(d, a), vec_block_apply_col_ones(n1, d, xs, N.nat_succ_inj(RM.vec_len(xs), n1, h1)))
def mat_vec_lift(+n: Nat, +d: Nat, +f: Vec.QVec(), +hf: {RM.vec_len(f) == n : Nat}) -> Vec.qvec_eq(RM.mat_vec(mat_lift(n, d), f), RM.vec_lift(d, f)):
  Vec.qvec_eq_trans(RM.mat_vec(mat_lift(n, d), f), ZZ.vec_block_apply(n, 1n, mat_col_ones(d), f), RM.vec_lift(d, f),
    ZZ.mat_vec_diag_blocks(n, d, 1n, mat_col_ones(d), mat_col_ones_shape(d), f, Equal.trans(Nat, RM.vec_len(f), n, N.nat_mul(n, 1n), hf, Equal.sym(Nat, N.nat_mul(n, 1n), n, N.nat_mul_one_r(n)))), vec_block_apply_col_ones(n, d, f, hf))

def tensor_A_hat(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> Vec.QMat():
  +n1 = RM.RotGraph.n(G1); +n2 = RM.RotGraph.n(G2); +d1 = RM.RotGraph.d(G1); +d2 = RM.RotGraph.d(G2); +Ntot = N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2))
  Mat.mat_mul(Ntot, tensor_Q(n1, n2, d1, d2), Mat.mat_mul(Ntot, ZZ.mat_kron(RM.RotGraph.A_hat(G1), RM.RotGraph.A_hat(G2)), tensor_P(n1, n2, d1, d2)))
def tensor_orth_conj(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> OrthConj:
  +n1 = RM.RotGraph.n(G1); +n2 = RM.RotGraph.n(G2); +d1 = RM.RotGraph.d(G1); +d2 = RM.RotGraph.d(G2); +m1 = N.nat_mul(n1, d1); +m2 = N.nat_mul(n2, d2)
  +A1 = RM.RotGraph.A_hat(G1); +A2 = RM.RotGraph.A_hat(G2); +hA1 = RM.RotGraph.hA_shape(G1); +hA2 = RM.RotGraph.hA_shape(G2)
  MkOrthConj{N.nat_mul(m1, m2), N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), tensor_P(n1, n2, d1, d2), tensor_Q(n1, n2, d1, d2), ZZ.mat_kron(A1, A2),
    tensor_P_shape(n1, n2, d1, d2), tensor_P_shape(n1, d1, n2, d2), ZZ.mat_kron_shape(m1, m1, m2, m2, A1, A2, hA1, hA2),
    tensor_P_transpose(n1, n2, d1, d2), ZZ.mat_kron_sym(m1, m2, A1, A2, hA1, hA2, RM.RotGraph.hA_sym(G1), RM.RotGraph.hA_sym(G2)),
    tensor_QP_inv(n1, d1, n2, d2), tensor_QP_inv(n1, n2, d1, d2), ZZ.mat_kron_inv(m1, m2, A1, A2, hA1, hA2, RM.RotGraph.hA_inv(G1), RM.RotGraph.hA_inv(G2))}
def qdot_LAL(+n: Nat, +d: Nat, +A: Vec.QMat(), +hA: Mat.mat_shape(N.nat_mul(n, d), N.nat_mul(n, d), A), +g: Vec.QVec(), +f: Vec.QVec(), +hg: {RM.vec_len(g) == n : Nat}, +hf: {RM.vec_len(f) == n : Nat}) ->
  B.Q.eq(Vec.qdot(g, RM.mat_vec(Mat.mat_mul(n, Mat.mat_transpose(n, mat_lift(n, d)), Mat.mat_mul(n, A, mat_lift(n, d))), f)), Vec.qdot(RM.vec_lift(d, g), RM.mat_vec(A, RM.vec_lift(d, f)))):
  +nd = N.nat_mul(n, d); +L = mat_lift(n, d); +hL = mat_lift_shape(n, d); +Lt = Mat.mat_transpose(n, L); +ALf = RM.mat_vec(A, RM.mat_vec(L, f))
  B.Q.eq_t3(Vec.qdot(g, RM.mat_vec(Mat.mat_mul(n, Lt, Mat.mat_mul(n, A, L)), f)), Vec.qdot(g, RM.mat_vec(Lt, ALf)), Vec.qdot(RM.mat_vec(L, g), ALf), Vec.qdot(RM.vec_lift(d, g), RM.mat_vec(A, RM.vec_lift(d, f))),
    Vec.qdot_congr(g, g, RM.mat_vec(Mat.mat_mul(n, Lt, Mat.mat_mul(n, A, L)), f), RM.mat_vec(Lt, ALf), Vec.qvec_eq_refl(g), orth_conj_act(nd, n, L, Lt, A, hL, Mat.mat_shape_transpose(nd, n, L, hL), hA, f, hf)),
    orth_conj_adj_Q(nd, n, L, Lt, hL, Mat.mat_eq_refl(Lt), g, ALf, hg, RM.mat_vec_len(nd, nd, A, RM.mat_vec(L, f), hA)),
    Vec.qdot_congr(RM.mat_vec(L, g), RM.vec_lift(d, g), ALf, RM.mat_vec(A, RM.vec_lift(d, f)), mat_vec_lift(n, d, g, hg), RM.mat_vec_congr(A, A, RM.mat_vec(L, f), RM.vec_lift(d, f), Mat.mat_eq_refl(A), mat_vec_lift(n, d, f, hf))))
def rot_qdot_lift_A(~G: RM.RotGraph, +u: Vec.QVec(), +v: Vec.QVec(), +hu: {RM.vec_len(u) == RM.RotGraph.n(G) : Nat}, +hv: {RM.vec_len(v) == RM.RotGraph.n(G) : Nat}) ->
  B.Q.eq(Vec.qdot(RM.vec_lift(RM.RotGraph.d(G), u), RM.mat_vec(RM.RotGraph.A_hat(G), RM.vec_lift(RM.RotGraph.d(G), v))), B.Q.mul(N.q_of_nat(RM.RotGraph.d(G)), Vec.qdot(u, RM.mat_vec(RM.RotGraph.W(G), v)))):
  +n = RM.RotGraph.n(G); +d = RM.RotGraph.d(G); +A = RM.RotGraph.A_hat(G); +Av = RM.mat_vec(A, RM.vec_lift(d, v))
  B.Q.eq_trans(Vec.qdot(RM.vec_lift(d, u), Av), B.Q.mul(N.q_of_nat(d), Vec.qdot(u, RM.vec_avg(n, d, Av))), B.Q.mul(N.q_of_nat(d), Vec.qdot(u, RM.mat_vec(RM.RotGraph.W(G), v))),
    RM.qdot_lift_eq_d_qdot_avg(n, d, u, Av, RM.RotGraph.hd(G), hu, RM.mat_vec_len(N.nat_mul(n, d), N.nat_mul(n, d), A, RM.vec_lift(d, v), RM.RotGraph.hA_shape(G))),
    B.Q.mul_congr_r(N.q_of_nat(d), Vec.qdot(u, RM.vec_avg(n, d, Av)), Vec.qdot(u, RM.mat_vec(RM.RotGraph.W(G), v)), Vec.qdot_congr(u, u, RM.vec_avg(n, d, Av), RM.mat_vec(RM.RotGraph.W(G), v), Vec.qvec_eq_refl(u), Vec.qvec_eq_sym(RM.mat_vec(RM.RotGraph.W(G), v), RM.vec_avg(n, d, Av), RM.RotGraph.hW_def(G, v, hv)))))

def tensor_LHS(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> Vec.QMat(): ZZ.mat_scale(N.q_of_nat(N.nat_mul(RM.RotGraph.d(G1), RM.RotGraph.d(G2))), ZZ.mat_kron(RM.RotGraph.W(G1), RM.RotGraph.W(G2)))
def tensor_RHS(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> Vec.QMat():
  +n12 = N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)); +L = mat_lift(n12, N.nat_mul(RM.RotGraph.d(G1), RM.RotGraph.d(G2)))
  Mat.mat_mul(n12, Mat.mat_transpose(n12, L), Mat.mat_mul(n12, tensor_A_hat(~G1, ~G2), L))
def tensor_LHS_shape(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> Mat.mat_shape(N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)), N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)), tensor_LHS(~G1, ~G2)):
  +n1 = RM.RotGraph.n(G1); +n2 = RM.RotGraph.n(G2); +n12 = N.nat_mul(n1, n2); +d12 = N.nat_mul(RM.RotGraph.d(G1), RM.RotGraph.d(G2))
  +Wt = ZZ.mat_kron(RM.RotGraph.W(G1), RM.RotGraph.W(G2)); +hWt = ZZ.mat_kron_shape(n1, n1, n2, n2, RM.RotGraph.W(G1), RM.RotGraph.W(G2), RM.RotGraph.hW_shape(G1), RM.RotGraph.hW_shape(G2))
  B.AndIntro{Equal.trans(Nat, Vec.list_len(Vec.QVec(), tensor_LHS(~G1, ~G2)), Vec.list_len(Vec.QVec(), Wt), n12, ZZ.mat_scale_len(N.q_of_nat(d12), Wt), ZZ.shape_rows(n12, n12, Wt, hWt)), ZZ.mat_scale_all_len(n12, N.q_of_nat(d12), Wt, ZZ.shape_all(n12, n12, Wt, hWt))}
def tensor_RHS_shape(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> Mat.mat_shape(N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)), N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)), tensor_RHS(~G1, ~G2)):
  +n12 = N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)); +d12 = N.nat_mul(RM.RotGraph.d(G1), RM.RotGraph.d(G2)); +Ntot = N.nat_mul(n12, d12); +L = mat_lift(n12, d12); +hL = mat_lift_shape(n12, d12)
  Mat.mat_shape_mul(n12, Ntot, n12, Mat.mat_transpose(n12, L), Mat.mat_mul(n12, tensor_A_hat(~G1, ~G2), L), Mat.mat_shape_transpose(Ntot, n12, L, hL), Mat.mat_shape_mul(Ntot, Ntot, n12, tensor_A_hat(~G1, ~G2), L, OrthConj.hA(tensor_orth_conj(~G1, ~G2)), hL))

type LenVecPair<-a: Nat, -b: Nat> is Data:
  MkLenVecPair{u: Vec.QVec(), v: Vec.QVec(), hu: {RM.vec_len(u) == a : Nat}, hv: {RM.vec_len(v) == b : Nat}}
def LenVecPair.kron(+a: Nat, +b: Nat, +p: LenVecPair<a, b>) -> Vec.QVec(): MkLenVecPair{u, v, _, _} = p; ZZ.vec_kron(u, v)

def tensor_walk_qdot_rank1(~G1: RM.RotGraph, ~G2: RM.RotGraph, +u1: Vec.QVec(), +v1: Vec.QVec(), +u2: Vec.QVec(), +v2: Vec.QVec(),
  +hu1: {RM.vec_len(u1) == RM.RotGraph.n(G1) : Nat}, +hv1: {RM.vec_len(v1) == RM.RotGraph.n(G2) : Nat}, +hu2: {RM.vec_len(u2) == RM.RotGraph.n(G1) : Nat}, +hv2: {RM.vec_len(v2) == RM.RotGraph.n(G2) : Nat}) ->
  B.Q.eq(Vec.qdot(ZZ.vec_kron(u1, v1), RM.mat_vec(tensor_LHS(~G1, ~G2), ZZ.vec_kron(u2, v2))), Vec.qdot(ZZ.vec_kron(u1, v1), RM.mat_vec(tensor_RHS(~G1, ~G2), ZZ.vec_kron(u2, v2)))):
  +n1 = RM.RotGraph.n(G1); +n2 = RM.RotGraph.n(G2); +d1 = RM.RotGraph.d(G1); +d2 = RM.RotGraph.d(G2); +n12 = N.nat_mul(n1, n2); +d12 = N.nat_mul(d1, d2)
  +m1 = N.nat_mul(n1, d1); +m2 = N.nat_mul(n2, d2); +Mtot = N.nat_mul(m1, m2); +Ntot = N.nat_mul(n12, d12)
  +W1 = RM.RotGraph.W(G1); +W2 = RM.RotGraph.W(G2); +A1 = RM.RotGraph.A_hat(G1); +A2 = RM.RotGraph.A_hat(G2); +hA1 = RM.RotGraph.hA_shape(G1); +hA2 = RM.RotGraph.hA_shape(G2)
  +K12 = ZZ.mat_kron(A1, A2); +hK12 = ZZ.mat_kron_shape(m1, m1, m2, m2, A1, A2, hA1, hA2); +P = tensor_P(n1, n2, d1, d2); +Q = tensor_Q(n1, n2, d1, d2); +hP = tensor_P_shape(n1, n2, d1, d2)
  +x1 = ZZ.vec_kron(u1, v1); +x2 = ZZ.vec_kron(u2, v2); +hx1 = ZZ.vec_kron_len_of(n1, n2, u1, v1, hu1, hv1); +hx2 = ZZ.vec_kron_len_of(n1, n2, u2, v2, hu2, hv2)
  +lu1 = RM.vec_lift(d1, u1); +lv1 = RM.vec_lift(d2, v1); +lu2 = RM.vec_lift(d1, u2); +lv2 = RM.vec_lift(d2, v2)
  +d1w1 = Vec.qdot(u1, RM.mat_vec(W1, u2)); +d2w2 = Vec.qdot(v1, RM.mat_vec(W2, v2)); +mid = B.Q.mul(B.Q.mul(N.q_of_nat(d1), d1w1), B.Q.mul(N.q_of_nat(d2), d2w2))
  +hL = B.Q.eq_t3(Vec.qdot(x1, RM.mat_vec(tensor_LHS(~G1, ~G2), x2)), B.Q.mul(N.q_of_nat(d12), Vec.qdot(x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2))), B.Q.mul(N.q_of_nat(d12), B.Q.mul(d1w1, d2w2)), mid,
    B.Q.eq_trans(Vec.qdot(x1, RM.mat_vec(tensor_LHS(~G1, ~G2), x2)), Vec.qdot(x1, Vec.qvec_scale(N.q_of_nat(d12), RM.mat_vec(ZZ.mat_kron(W1, W2), x2))), B.Q.mul(N.q_of_nat(d12), Vec.qdot(x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2))),
      Vec.qdot_congr(x1, x1, RM.mat_vec(tensor_LHS(~G1, ~G2), x2), Vec.qvec_scale(N.q_of_nat(d12), RM.mat_vec(ZZ.mat_kron(W1, W2), x2)), Vec.qvec_eq_refl(x1), mat_vec_scale_mat(N.q_of_nat(d12), ZZ.mat_kron(W1, W2), x2)), Vec.qdot_scale_r(N.q_of_nat(d12), x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2))),
    B.Q.mul_congr_r(N.q_of_nat(d12), Vec.qdot(x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2)), B.Q.mul(d1w1, d2w2),
      B.Q.eq_trans(Vec.qdot(x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2)), Vec.qdot(x1, ZZ.vec_kron(RM.mat_vec(W1, u2), RM.mat_vec(W2, v2))), B.Q.mul(d1w1, d2w2),
        Vec.qdot_congr(x1, x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2), ZZ.vec_kron(RM.mat_vec(W1, u2), RM.mat_vec(W2, v2)), Vec.qvec_eq_refl(x1), ZZ.mat_vec_kron(n1, n2, W1, W2, u2, v2, ZZ.shape_all(n1, n1, W1, RM.RotGraph.hW_shape(G1)), ZZ.shape_all(n2, n2, W2, RM.RotGraph.hW_shape(G2)), hu2, hv2)),
        ZZ.qdot_vec_kron(u1, RM.mat_vec(W1, u2), v1, RM.mat_vec(W2, v2), Equal.trans(Nat, RM.vec_len(u1), n1, RM.vec_len(RM.mat_vec(W1, u2)), hu1, Equal.sym(Nat, RM.vec_len(RM.mat_vec(W1, u2)), n1, RM.mat_vec_len(n1, n1, W1, u2, RM.RotGraph.hW_shape(G1)))), Equal.trans(Nat, RM.vec_len(v1), n2, RM.vec_len(RM.mat_vec(W2, v2)), hv1, Equal.sym(Nat, RM.vec_len(RM.mat_vec(W2, v2)), n2, RM.mat_vec_len(n2, n2, W2, v2, RM.RotGraph.hW_shape(G2))))))),
    R.Ring.q_eq_ideal({Con{N.q_of_nat(d12), Con{N.q_of_nat(d1), Con{N.q_of_nat(d2), Con{d1w1, Con{d2w2, Nil{}}}}}} : R.QEnv()}, R.QMul{R.QV{0}, R.QMul{R.QV{3}, R.QV{4}}}, R.QMul{R.QMul{R.QV{1}, R.QV{3}}, R.QMul{R.QV{2}, R.QV{4}}}, Con{R.EqHyp{R.QMul{R.QV{3}, R.QV{4}}, R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}, N.q_of_nat_mul(d1, d2)}, Nil{}}, {==}))
  +hR1 = B.Q.eq_t3(Vec.qdot(x1, RM.mat_vec(tensor_RHS(~G1, ~G2), x2)), Vec.qdot(RM.vec_lift(d12, x1), RM.mat_vec(tensor_A_hat(~G1, ~G2), RM.vec_lift(d12, x2))),
    Vec.qdot(RM.mat_vec(P, RM.vec_lift(d12, x1)), RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2)))), Vec.qdot(ZZ.vec_kron(lu1, lv1), RM.mat_vec(K12, ZZ.vec_kron(lu2, lv2))),
    qdot_LAL(n12, d12, tensor_A_hat(~G1, ~G2), OrthConj.hA(tensor_orth_conj(~G1, ~G2)), x1, x2, hx1, hx2),
    B.Q.eq_trans(Vec.qdot(RM.vec_lift(d12, x1), RM.mat_vec(tensor_A_hat(~G1, ~G2), RM.vec_lift(d12, x2))), Vec.qdot(RM.vec_lift(d12, x1), RM.mat_vec(Q, RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2))))), Vec.qdot(RM.mat_vec(P, RM.vec_lift(d12, x1)), RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2)))),
      Vec.qdot_congr(RM.vec_lift(d12, x1), RM.vec_lift(d12, x1), RM.mat_vec(tensor_A_hat(~G1, ~G2), RM.vec_lift(d12, x2)), RM.mat_vec(Q, RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2)))), Vec.qvec_eq_refl(RM.vec_lift(d12, x1)), orth_conj_act(Mtot, Ntot, P, Q, K12, hP, tensor_P_shape(n1, d1, n2, d2), hK12, RM.vec_lift(d12, x2), RM.vec_lift_len_of(n12, d12, x2, hx2))),
      orth_conj_adj_Q(Mtot, Ntot, P, Q, hP, tensor_P_transpose(n1, n2, d1, d2), RM.vec_lift(d12, x1), RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2))), RM.vec_lift_len_of(n12, d12, x1, hx1), RM.mat_vec_len(Mtot, Mtot, K12, RM.mat_vec(P, RM.vec_lift(d12, x2)), hK12))),
    Vec.qdot_congr(RM.mat_vec(P, RM.vec_lift(d12, x1)), ZZ.vec_kron(lu1, lv1), RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2))), RM.mat_vec(K12, ZZ.vec_kron(lu2, lv2)),
      tensor_P_lift_kron(n1, n2, d1, d2, u1, v1, hu1, hv1), RM.mat_vec_congr(K12, K12, RM.mat_vec(P, RM.vec_lift(d12, x2)), ZZ.vec_kron(lu2, lv2), Mat.mat_eq_refl(K12), tensor_P_lift_kron(n1, n2, d1, d2, u2, v2, hu2, hv2))))
  +hR2 = B.Q.eq_t3(Vec.qdot(ZZ.vec_kron(lu1, lv1), RM.mat_vec(K12, ZZ.vec_kron(lu2, lv2))), Vec.qdot(ZZ.vec_kron(lu1, lv1), ZZ.vec_kron(RM.mat_vec(A1, lu2), RM.mat_vec(A2, lv2))), B.Q.mul(Vec.qdot(lu1, RM.mat_vec(A1, lu2)), Vec.qdot(lv1, RM.mat_vec(A2, lv2))), mid,
    Vec.qdot_congr(ZZ.vec_kron(lu1, lv1), ZZ.vec_kron(lu1, lv1), RM.mat_vec(K12, ZZ.vec_kron(lu2, lv2)), ZZ.vec_kron(RM.mat_vec(A1, lu2), RM.mat_vec(A2, lv2)), Vec.qvec_eq_refl(ZZ.vec_kron(lu1, lv1)), ZZ.mat_vec_kron(m1, m2, A1, A2, lu2, lv2, ZZ.shape_all(m1, m1, A1, hA1), ZZ.shape_all(m2, m2, A2, hA2), RM.vec_lift_len_of(n1, d1, u2, hu2), RM.vec_lift_len_of(n2, d2, v2, hv2))),
    ZZ.qdot_vec_kron(lu1, RM.mat_vec(A1, lu2), lv1, RM.mat_vec(A2, lv2), Equal.trans(Nat, RM.vec_len(lu1), m1, RM.vec_len(RM.mat_vec(A1, lu2)), RM.vec_lift_len_of(n1, d1, u1, hu1), Equal.sym(Nat, RM.vec_len(RM.mat_vec(A1, lu2)), m1, RM.mat_vec_len(m1, m1, A1, lu2, hA1))), Equal.trans(Nat, RM.vec_len(lv1), m2, RM.vec_len(RM.mat_vec(A2, lv2)), RM.vec_lift_len_of(n2, d2, v1, hv1), Equal.sym(Nat, RM.vec_len(RM.mat_vec(A2, lv2)), m2, RM.mat_vec_len(m2, m2, A2, lv2, hA2)))),
    B.Q.mul_congr(Vec.qdot(lu1, RM.mat_vec(A1, lu2)), B.Q.mul(N.q_of_nat(d1), d1w1), Vec.qdot(lv1, RM.mat_vec(A2, lv2)), B.Q.mul(N.q_of_nat(d2), d2w2), rot_qdot_lift_A(~G1, u1, u2, hu1, hu2), rot_qdot_lift_A(~G2, v1, v2, hv1, hv2)))
  B.Q.eq_trans(Vec.qdot(x1, RM.mat_vec(tensor_LHS(~G1, ~G2), x2)), mid, Vec.qdot(x1, RM.mat_vec(tensor_RHS(~G1, ~G2), x2)), hL,
    B.Q.eq_sym(Vec.qdot(x1, RM.mat_vec(tensor_RHS(~G1, ~G2), x2)), mid, B.Q.eq_trans(Vec.qdot(x1, RM.mat_vec(tensor_RHS(~G1, ~G2), x2)), Vec.qdot(ZZ.vec_kron(lu1, lv1), RM.mat_vec(K12, ZZ.vec_kron(lu2, lv2))), mid, hR1, hR2)))
def tensor_walk_qdot_pair(~G1: RM.RotGraph, ~G2: RM.RotGraph, +p: LenVecPair<RM.RotGraph.n(G1), RM.RotGraph.n(G2)>, +u1: Vec.QVec(), +v1: Vec.QVec(), +hu1: {RM.vec_len(u1) == RM.RotGraph.n(G1) : Nat}, +hv1: {RM.vec_len(v1) == RM.RotGraph.n(G2) : Nat}) ->
  B.Q.eq(Vec.qdot(ZZ.vec_kron(u1, v1), RM.mat_vec(tensor_LHS(~G1, ~G2), LenVecPair.kron(RM.RotGraph.n(G1), RM.RotGraph.n(G2), p))), Vec.qdot(ZZ.vec_kron(u1, v1), RM.mat_vec(tensor_RHS(~G1, ~G2), LenVecPair.kron(RM.RotGraph.n(G1), RM.RotGraph.n(G2), p)))):
  match p:
    case MkLenVecPair{+a2, +b2, +ha2, +hb2}: tensor_walk_qdot_rank1(~G1, ~G2, u1, v1, a2, b2, hu1, hv1, ha2, hb2)
def tensor_walk_mat_eq(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> Mat.mat_eq(tensor_LHS(~G1, ~G2), tensor_RHS(~G1, ~G2)):
  mat_eq_of_kron_vec(~Unit, ~(_ => N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2))), ~(_ => RM.RotGraph.n(G1)), ~(_ => RM.RotGraph.n(G2)), ~(_ => tensor_LHS(~G1, ~G2)), ~(_ => tensor_RHS(~G1, ~G2)),
    ~(_ => +u2 => +v2 => +hu2 => +hv2 =>
      +n12 = N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)); +x2 = ZZ.vec_kron(u2, v2)
      qvec_eq_of_kron_qdot(~LenVecPair<RM.RotGraph.n(G1), RM.RotGraph.n(G2)>, ~(_ => RM.RotGraph.n(G1)), ~(_ => RM.RotGraph.n(G2)),
        ~(+p => RM.mat_vec(tensor_LHS(~G1, ~G2), LenVecPair.kron(RM.RotGraph.n(G1), RM.RotGraph.n(G2), p))), ~(+p => RM.mat_vec(tensor_RHS(~G1, ~G2), LenVecPair.kron(RM.RotGraph.n(G1), RM.RotGraph.n(G2), p))),
        ~(+p => +u1 => +v1 => +hu1 => +hv1 => tensor_walk_qdot_pair(~G1, ~G2, p, u1, v1, hu1, hv1)),
        MkLenVecPair{u2, v2, hu2, hv2}, RM.mat_vec_len(n12, n12, tensor_LHS(~G1, ~G2), x2, tensor_LHS_shape(~G1, ~G2)), RM.mat_vec_len(n12, n12, tensor_RHS(~G1, ~G2), x2, tensor_RHS_shape(~G1, ~G2)))),
    Unit{}, tensor_LHS_shape(~G1, ~G2), tensor_RHS_shape(~G1, ~G2))
def tensor_walk_def(~G1: RM.RotGraph, ~G2: RM.RotGraph, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(ZZ.mat_kron(RM.RotGraph.W(G1), RM.RotGraph.W(G2)), f), RM.vec_avg(N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)), N.nat_mul(RM.RotGraph.d(G1), RM.RotGraph.d(G2)), RM.mat_vec(tensor_A_hat(~G1, ~G2), RM.vec_lift(N.nat_mul(RM.RotGraph.d(G1), RM.RotGraph.d(G2)), f)))):
  +n1 = RM.RotGraph.n(G1); +n2 = RM.RotGraph.n(G2); +d1 = RM.RotGraph.d(G1); +d2 = RM.RotGraph.d(G2); +n12 = N.nat_mul(n1, n2); +d12 = N.nat_mul(d1, d2); +Ntot = N.nat_mul(n12, d12)
  +hd12 = N.nat_mul_ge1(d1, d2, RM.RotGraph.hd(G1), RM.RotGraph.hd(G2)); +qd = N.q_of_nat(d12); +Wt = ZZ.mat_kron(RM.RotGraph.W(G1), RM.RotGraph.W(G2))
  +At = tensor_A_hat(~G1, ~G2); +hAt = OrthConj.hA(tensor_orth_conj(~G1, ~G2)); +u = RM.mat_vec(Wt, f); +v = RM.vec_avg(n12, d12, RM.mat_vec(At, RM.vec_lift(d12, f)))
  +hu = RM.mat_vec_len(n12, n12, Wt, f, ZZ.mat_kron_shape(n1, n1, n2, n2, RM.RotGraph.W(G1), RM.RotGraph.W(G2), RM.RotGraph.hW_shape(G1), RM.RotGraph.hW_shape(G2)))
  +hl = Equal.trans(Nat, RM.vec_len(u), n12, RM.vec_len(v), hu, Equal.sym(Nat, RM.vec_len(v), n12, RM.vec_avg_len(n12, d12, RM.mat_vec(At, RM.vec_lift(d12, f)))))
  +g = Vec.qvec_sub(u, v); +hg = Equal.trans(Nat, RM.vec_len(g), RM.vec_len(u), n12, Vec.qvec_sub_len(u, v, hl), hu)
  +hL = B.Q.eq_trans(B.Q.mul(qd, Vec.qdot(g, u)), Vec.qdot(g, Vec.qvec_scale(qd, u)), Vec.qdot(g, RM.mat_vec(tensor_LHS(~G1, ~G2), f)),
    B.Q.eq_sym(Vec.qdot(g, Vec.qvec_scale(qd, u)), B.Q.mul(qd, Vec.qdot(g, u)), Vec.qdot_scale_r(qd, g, u)),
    Vec.qdot_congr(g, g, Vec.qvec_scale(qd, u), RM.mat_vec(tensor_LHS(~G1, ~G2), f), Vec.qvec_eq_refl(g), Vec.qvec_eq_sym(RM.mat_vec(tensor_LHS(~G1, ~G2), f), Vec.qvec_scale(qd, u), mat_vec_scale_mat(qd, Wt, f))))
  +hR = B.Q.eq_trans(Vec.qdot(g, RM.mat_vec(tensor_RHS(~G1, ~G2), f)), Vec.qdot(RM.vec_lift(d12, g), RM.mat_vec(At, RM.vec_lift(d12, f))), B.Q.mul(qd, Vec.qdot(g, v)),
    qdot_LAL(n12, d12, At, hAt, g, f, hg, hf), RM.qdot_lift_eq_d_qdot_avg(n12, d12, g, RM.mat_vec(At, RM.vec_lift(d12, f)), hd12, hg, RM.mat_vec_len(Ntot, Ntot, At, RM.vec_lift(d12, f), hAt)))
  ZZ.qvec_eq_of_qdot(u, v, hl, RM.q_mul_pos_cancel_eq(qd, Vec.qdot(g, u), Vec.qdot(g, v), N.q_of_nat_pos(d12, hd12), B.Q.eq_t3(B.Q.mul(qd, Vec.qdot(g, u)), Vec.qdot(g, RM.mat_vec(tensor_LHS(~G1, ~G2), f)), Vec.qdot(g, RM.mat_vec(tensor_RHS(~G1, ~G2), f)), B.Q.mul(qd, Vec.qdot(g, v)),
    hL, Vec.qdot_congr(g, g, RM.mat_vec(tensor_LHS(~G1, ~G2), f), RM.mat_vec(tensor_RHS(~G1, ~G2), f), Vec.qvec_eq_refl(g), RM.mat_vec_congr(tensor_LHS(~G1, ~G2), tensor_RHS(~G1, ~G2), f, f, tensor_walk_mat_eq(~G1, ~G2), Vec.qvec_eq_refl(f))), hR)))

def rot_tensor(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> RM.RotGraph:
  +n1 = RM.RotGraph.n(G1); +n2 = RM.RotGraph.n(G2); +d1 = RM.RotGraph.d(G1); +d2 = RM.RotGraph.d(G2); +n12 = N.nat_mul(n1, n2); +d12 = N.nat_mul(d1, d2)
  +m1 = N.nat_mul(n1, d1); +m2 = N.nat_mul(n2, d2); +Mtot = N.nat_mul(m1, m2); +Ntot = N.nat_mul(n12, d12)
  +A1 = RM.RotGraph.A_hat(G1); +A2 = RM.RotGraph.A_hat(G2); +K12 = ZZ.mat_kron(A1, A2); +P = tensor_P(n1, n2, d1, d2); +Q = tensor_Q(n1, n2, d1, d2); +oc = tensor_orth_conj(~G1, ~G2); +oN = RM.vec_ones(Ntot); +oM = RM.vec_ones(Mtot)
  +hA1 = Vec.qvec_eq_t3(RM.mat_vec(tensor_A_hat(~G1, ~G2), oN), RM.mat_vec(Q, RM.mat_vec(K12, RM.mat_vec(P, oN))), RM.mat_vec(Q, oM), oN,
    orth_conj_act(Mtot, Ntot, P, Q, K12, tensor_P_shape(n1, n2, d1, d2), tensor_P_shape(n1, d1, n2, d2), ZZ.mat_kron_shape(m1, m1, m2, m2, A1, A2, RM.RotGraph.hA_shape(G1), RM.RotGraph.hA_shape(G2)), oN, RM.vec_ones_len(Ntot)),
    RM.mat_vec_congr(Q, Q, RM.mat_vec(K12, RM.mat_vec(P, oN)), oM, Mat.mat_eq_refl(Q), Vec.qvec_eq_trans(RM.mat_vec(K12, RM.mat_vec(P, oN)), RM.mat_vec(K12, oM), oM, RM.mat_vec_congr(K12, K12, RM.mat_vec(P, oN), oM, Mat.mat_eq_refl(K12), tensor_P_ones(n1, n2, d1, d2)), ZZ.mat_kron_ones(m1, m2, A1, A2, RM.RotGraph.hA_shape(G1), RM.RotGraph.hA_shape(G2), RM.RotGraph.hA_ones(G1), RM.RotGraph.hA_ones(G2)))),
    tensor_P_ones(n1, d1, n2, d2))
  RM.MkRotGraph{n12, d12, N.nat_mul_ge1(n1, n2, RM.RotGraph.hn(G1), RM.RotGraph.hn(G2)), N.nat_mul_ge1(d1, d2, RM.RotGraph.hd(G1), RM.RotGraph.hd(G2)),
    tensor_A_hat(~G1, ~G2), OrthConj.hA(oc), orth_conj_sym(oc), orth_conj_inv(oc), hA1,
    ZZ.mat_kron(RM.RotGraph.W(G1), RM.RotGraph.W(G2)), ZZ.mat_kron_shape(n1, n1, n2, n2, RM.RotGraph.W(G1), RM.RotGraph.W(G2), RM.RotGraph.hW_shape(G1), RM.RotGraph.hW_shape(G2)), +f => hf => tensor_walk_def(~G1, ~G2, f, hf)}

def rot_tensor_n(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> {RM.RotGraph.n(rot_tensor(~G1, ~G2)) == N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)) : Nat}: {==}
def rot_tensor_d(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> {RM.RotGraph.d(rot_tensor(~G1, ~G2)) == N.nat_mul(RM.RotGraph.d(G1), RM.RotGraph.d(G2)) : Nat}: {==}
def rot_tensor_W(~G1: RM.RotGraph, ~G2: RM.RotGraph) -> {RM.RotGraph.W(rot_tensor(~G1, ~G2)) == ZZ.mat_kron(RM.RotGraph.W(G1), RM.RotGraph.W(G2)) : Vec.QMat()}: {==}

# --- 4. Pure-Rational Tensor Spectral Bound: `s(G1 (x) G2) <= s` ---

type KronComm is Data:
  MkKronComm{rA: Nat, cA: Nat, rB: Nat, cB: Nat, A: Vec.QMat(), Bm: Vec.QMat(), hA: Mat.mat_shape(rA, cA, A), hB: Mat.mat_shape(rB, cB, Bm)}
def KronComm.r(+e: KronComm) -> Nat: MkKronComm{+ra, _, +rb, _, _, _, _, _} = e; N.nat_mul(rb, ra)
def KronComm.a(+e: KronComm) -> Nat: MkKronComm{_, ca, _, _, _, _, _, _} = e; ca
def KronComm.b(+e: KronComm) -> Nat: MkKronComm{_, _, _, cb, _, _, _, _} = e; cb
def KronComm.L(+e: KronComm) -> Vec.QMat(): MkKronComm{+ra, +ca, +rb, +cb, +Ae, +Be, _, _} = e; Mat.mat_mul(N.nat_mul(ca, cb), rect_swap(ra, rb), ZZ.mat_kron(Ae, Be))
def KronComm.R(+e: KronComm) -> Vec.QMat(): MkKronComm{_, +ca, _, +cb, +Ae, +Be, _, _} = e; Mat.mat_mul(N.nat_mul(ca, cb), ZZ.mat_kron(Be, Ae), rect_swap(ca, cb))
def rect_swap_kron_comm.act(+e: KronComm, +u: Vec.QVec(), +v: Vec.QVec(), hu: {RM.vec_len(u) == KronComm.a(e) : Nat}, hv: {RM.vec_len(v) == KronComm.b(e) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(KronComm.L(e), ZZ.vec_kron(u, v)), RM.mat_vec(KronComm.R(e), ZZ.vec_kron(u, v))):
  match e hu hv:
    case MkKronComm{+ra, +ca, +rb, +cb, +Ae, +Be, +hAe, +hBe} +hu1 +hv1:
      +uv = ZZ.vec_kron(u, v); +huv = ZZ.vec_kron_len_of(ca, cb, u, v, hu1, hv1); +Au = RM.mat_vec(Ae, u); +Bv = RM.mat_vec(Be, v)
      +hL = Vec.qvec_eq_t3(RM.mat_vec(Mat.mat_mul(N.nat_mul(ca, cb), rect_swap(ra, rb), ZZ.mat_kron(Ae, Be)), uv), RM.mat_vec(rect_swap(ra, rb), RM.mat_vec(ZZ.mat_kron(Ae, Be), uv)), RM.mat_vec(rect_swap(ra, rb), ZZ.vec_kron(Au, Bv)), ZZ.vec_kron(Bv, Au),
        RM.mat_vec_mul_assoc(N.nat_mul(rb, ra), N.nat_mul(ra, rb), N.nat_mul(ca, cb), rect_swap(ra, rb), ZZ.mat_kron(Ae, Be), uv, rect_swap_shape(ra, rb), ZZ.mat_kron_shape(ra, ca, rb, cb, Ae, Be, hAe, hBe), huv),
        RM.mat_vec_congr(rect_swap(ra, rb), rect_swap(ra, rb), RM.mat_vec(ZZ.mat_kron(Ae, Be), uv), ZZ.vec_kron(Au, Bv), Mat.mat_eq_refl(rect_swap(ra, rb)), ZZ.mat_vec_kron(ca, cb, Ae, Be, u, v, ZZ.shape_all(ra, ca, Ae, hAe), ZZ.shape_all(rb, cb, Be, hBe), hu1, hv1)),
        rect_swap_kron(ra, rb, Au, Bv, RM.mat_vec_len(ra, ca, Ae, u, hAe), RM.mat_vec_len(rb, cb, Be, v, hBe)))
      +hR = Vec.qvec_eq_t3(RM.mat_vec(Mat.mat_mul(N.nat_mul(ca, cb), ZZ.mat_kron(Be, Ae), rect_swap(ca, cb)), uv), RM.mat_vec(ZZ.mat_kron(Be, Ae), RM.mat_vec(rect_swap(ca, cb), uv)), RM.mat_vec(ZZ.mat_kron(Be, Ae), ZZ.vec_kron(v, u)), ZZ.vec_kron(Bv, Au),
        RM.mat_vec_mul_assoc(N.nat_mul(rb, ra), N.nat_mul(cb, ca), N.nat_mul(ca, cb), ZZ.mat_kron(Be, Ae), rect_swap(ca, cb), uv, ZZ.mat_kron_shape(rb, cb, ra, ca, Be, Ae, hBe, hAe), rect_swap_shape(ca, cb), huv),
        RM.mat_vec_congr(ZZ.mat_kron(Be, Ae), ZZ.mat_kron(Be, Ae), RM.mat_vec(rect_swap(ca, cb), uv), ZZ.vec_kron(v, u), Mat.mat_eq_refl(ZZ.mat_kron(Be, Ae)), rect_swap_kron(ca, cb, u, v, hu1, hv1)),
        ZZ.mat_vec_kron(cb, ca, Be, Ae, v, u, ZZ.shape_all(rb, cb, Be, hBe), ZZ.shape_all(ra, ca, Ae, hAe), hv1, hu1))
      Vec.qvec_eq_trans(RM.mat_vec(Mat.mat_mul(N.nat_mul(ca, cb), rect_swap(ra, rb), ZZ.mat_kron(Ae, Be)), uv), ZZ.vec_kron(Bv, Au), RM.mat_vec(Mat.mat_mul(N.nat_mul(ca, cb), ZZ.mat_kron(Be, Ae), rect_swap(ca, cb)), uv), hL, Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_mul(N.nat_mul(ca, cb), ZZ.mat_kron(Be, Ae), rect_swap(ca, cb)), uv), ZZ.vec_kron(Bv, Au), hR))
def rect_swap_kron_comm(+rA: Nat, +cA: Nat, +rB: Nat, +cB: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), +hA: Mat.mat_shape(rA, cA, A), +hB: Mat.mat_shape(rB, cB, Bm)) ->
  Mat.mat_eq(Mat.mat_mul(N.nat_mul(cA, cB), rect_swap(rA, rB), ZZ.mat_kron(A, Bm)), Mat.mat_mul(N.nat_mul(cA, cB), ZZ.mat_kron(Bm, A), rect_swap(cA, cB))):
  mat_eq_of_kron_vec(~KronComm, ~KronComm.r, ~KronComm.a, ~KronComm.b, ~KronComm.L, ~KronComm.R, ~rect_swap_kron_comm.act, MkKronComm{rA, cA, rB, cB, A, Bm, hA, hB},
    Mat.mat_shape_mul(N.nat_mul(rB, rA), N.nat_mul(rA, rB), N.nat_mul(cA, cB), rect_swap(rA, rB), ZZ.mat_kron(A, Bm), rect_swap_shape(rA, rB), ZZ.mat_kron_shape(rA, cA, rB, cB, A, Bm, hA, hB)),
    Mat.mat_shape_mul(N.nat_mul(rB, rA), N.nat_mul(cB, cA), N.nat_mul(cA, cB), ZZ.mat_kron(Bm, A), rect_swap(cA, cB), ZZ.mat_kron_shape(rB, cB, rA, cA, Bm, A, hB, hA), rect_swap_shape(cA, cB)))

def kron_W_id_contraction(~G1: RM.RotGraph, +n2: Nat, +z: Vec.QVec(), +hz: {RM.vec_len(z) == N.nat_mul(RM.RotGraph.n(G1), n2) : Nat}) ->
  B.Q.le(RM.norm_sq(RM.mat_vec(ZZ.mat_kron(RM.RotGraph.W(G1), Mat.mat_id(n2)), z)), RM.norm_sq(z)):
  +n1 = RM.RotGraph.n(G1); +n12 = N.nat_mul(n1, n2); +n21 = N.nat_mul(n2, n1); +W1 = RM.RotGraph.W(G1); +hW1 = RM.RotGraph.hW_shape(G1)
  +M1 = ZZ.mat_kron(W1, Mat.mat_id(n2)); +hM1 = ZZ.mat_kron_shape(n1, n1, n2, n2, W1, Mat.mat_id(n2), hW1, Mat.mat_shape_id(n2))
  +B1 = ZZ.zz_B_tilde(n2, W1); +hB1 = ZZ.mat_kron_shape(n2, n2, n1, n1, Mat.mat_id(n2), W1, Mat.mat_shape_id(n2), hW1); +S = rect_swap(n1, n2); +hS = rect_swap_shape(n1, n2)
  +hsw = Vec.qvec_eq_t3(RM.mat_vec(S, RM.mat_vec(M1, z)), RM.mat_vec(Mat.mat_mul(n12, S, M1), z), RM.mat_vec(Mat.mat_mul(n12, B1, S), z), RM.mat_vec(B1, RM.mat_vec(S, z)),
    Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_mul(n12, S, M1), z), RM.mat_vec(S, RM.mat_vec(M1, z)), RM.mat_vec_mul_assoc(n21, n12, n12, S, M1, z, hS, hM1, hz)),
    RM.mat_vec_congr(Mat.mat_mul(n12, S, M1), Mat.mat_mul(n12, B1, S), z, z, rect_swap_kron_comm(n1, n1, n2, n2, W1, Mat.mat_id(n2), hW1, Mat.mat_shape_id(n2)), Vec.qvec_eq_refl(z)), RM.mat_vec_mul_assoc(n21, n21, n12, B1, S, z, hB1, hS, hz))
  B.Q.le_rw(RM.norm_sq(RM.mat_vec(B1, RM.mat_vec(S, z))), RM.norm_sq(RM.mat_vec(M1, z)), RM.norm_sq(RM.mat_vec(S, z)), RM.norm_sq(z),
    B.Q.eq_trans(RM.norm_sq(RM.mat_vec(B1, RM.mat_vec(S, z))), RM.norm_sq(RM.mat_vec(S, RM.mat_vec(M1, z))), RM.norm_sq(RM.mat_vec(M1, z)), RM.norm_sq_congr(RM.mat_vec(B1, RM.mat_vec(S, z)), RM.mat_vec(S, RM.mat_vec(M1, z)), Vec.qvec_eq_sym(RM.mat_vec(S, RM.mat_vec(M1, z)), RM.mat_vec(B1, RM.mat_vec(S, z)), hsw)), rect_swap_norm_sq(n1, n2, RM.mat_vec(M1, z), RM.mat_vec_len(n12, n12, M1, z, hM1))),
    rect_swap_norm_sq(n1, n2, z, hz), ZZ.B_tilde_contraction(~G1, n2, RM.mat_vec(S, z), RM.mat_vec_len(n21, n12, S, z, hS)))

def tensor_W_factor(~G1: RM.RotGraph, ~G2: RM.RotGraph, +x: Vec.QVec(), +hx: {RM.vec_len(x) == N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(ZZ.mat_kron(RM.RotGraph.W(G1), RM.RotGraph.W(G2)), x), RM.mat_vec(ZZ.mat_kron(RM.RotGraph.W(G1), Mat.mat_id(RM.RotGraph.n(G2))), RM.mat_vec(ZZ.zz_B_tilde(RM.RotGraph.n(G1), RM.RotGraph.W(G2)), x))):
  +n1 = RM.RotGraph.n(G1); +n2 = RM.RotGraph.n(G2); +n12 = N.nat_mul(n1, n2); +W1 = RM.RotGraph.W(G1); +W2 = RM.RotGraph.W(G2); +hW1 = RM.RotGraph.hW_shape(G1); +hW2 = RM.RotGraph.hW_shape(G2)
  +M1 = ZZ.mat_kron(W1, Mat.mat_id(n2)); +M2 = ZZ.zz_B_tilde(n1, W2)
  +hM1 = ZZ.mat_kron_shape(n1, n1, n2, n2, W1, Mat.mat_id(n2), hW1, Mat.mat_shape_id(n2)); +hM2 = ZZ.mat_kron_shape(n1, n1, n2, n2, Mat.mat_id(n1), W2, Mat.mat_shape_id(n1), hW2)
  +hfac = mat_eq_of_kron_vec(~Unit, ~(_ => N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2))), ~(_ => RM.RotGraph.n(G1)), ~(_ => RM.RotGraph.n(G2)),
    ~(_ => ZZ.mat_kron(RM.RotGraph.W(G1), RM.RotGraph.W(G2))), ~(_ => Mat.mat_mul(N.nat_mul(RM.RotGraph.n(G1), RM.RotGraph.n(G2)), ZZ.mat_kron(RM.RotGraph.W(G1), Mat.mat_id(RM.RotGraph.n(G2))), ZZ.zz_B_tilde(RM.RotGraph.n(G1), RM.RotGraph.W(G2)))),
    ~(_ => +u => +v => +hu => +hv =>
      +a = RM.RotGraph.n(G1); +b = RM.RotGraph.n(G2); +ab = N.nat_mul(a, b); +A = RM.RotGraph.W(G1); +Bm = RM.RotGraph.W(G2); +hA = RM.RotGraph.hW_shape(G1); +hB = RM.RotGraph.hW_shape(G2)
      +P1 = ZZ.mat_kron(A, Mat.mat_id(b)); +P2 = ZZ.zz_B_tilde(a, Bm); +uv = ZZ.vec_kron(u, v)
      +hP1 = ZZ.mat_kron_shape(a, a, b, b, A, Mat.mat_id(b), hA, Mat.mat_shape_id(b)); +hP2 = ZZ.mat_kron_shape(a, a, b, b, Mat.mat_id(a), Bm, Mat.mat_shape_id(a), hB)
      +hR = Vec.qvec_eq_t3(RM.mat_vec(Mat.mat_mul(ab, P1, P2), uv), RM.mat_vec(P1, RM.mat_vec(P2, uv)), RM.mat_vec(P1, ZZ.vec_kron(u, RM.mat_vec(Bm, v))), ZZ.vec_kron(RM.mat_vec(A, u), RM.mat_vec(Bm, v)),
        RM.mat_vec_mul_assoc(ab, ab, ab, P1, P2, uv, hP1, hP2, ZZ.vec_kron_len_of(a, b, u, v, hu, hv)),
        RM.mat_vec_congr(P1, P1, RM.mat_vec(P2, uv), ZZ.vec_kron(u, RM.mat_vec(Bm, v)), Mat.mat_eq_refl(P1), Vec.qvec_eq_trans(RM.mat_vec(P2, uv), ZZ.vec_kron(RM.mat_vec(Mat.mat_id(a), u), RM.mat_vec(Bm, v)), ZZ.vec_kron(u, RM.mat_vec(Bm, v)), ZZ.mat_vec_kron(a, b, Mat.mat_id(a), Bm, u, v, ZZ.shape_all(a, a, Mat.mat_id(a), Mat.mat_shape_id(a)), ZZ.shape_all(b, b, Bm, hB), hu, hv), ZZ.vec_kron_congr(RM.mat_vec(Mat.mat_id(a), u), u, RM.mat_vec(Bm, v), RM.mat_vec(Bm, v), RM.mat_vec_id(a, u, hu), Vec.qvec_eq_refl(RM.mat_vec(Bm, v))))),
        Vec.qvec_eq_trans(RM.mat_vec(P1, ZZ.vec_kron(u, RM.mat_vec(Bm, v))), ZZ.vec_kron(RM.mat_vec(A, u), RM.mat_vec(Mat.mat_id(b), RM.mat_vec(Bm, v))), ZZ.vec_kron(RM.mat_vec(A, u), RM.mat_vec(Bm, v)), ZZ.mat_vec_kron(a, b, A, Mat.mat_id(b), u, RM.mat_vec(Bm, v), ZZ.shape_all(a, a, A, hA), ZZ.shape_all(b, b, Mat.mat_id(b), Mat.mat_shape_id(b)), hu, RM.mat_vec_len(b, b, Bm, v, hB)), ZZ.vec_kron_congr(RM.mat_vec(A, u), RM.mat_vec(A, u), RM.mat_vec(Mat.mat_id(b), RM.mat_vec(Bm, v)), RM.mat_vec(Bm, v), Vec.qvec_eq_refl(RM.mat_vec(A, u)), RM.mat_vec_id(b, RM.mat_vec(Bm, v), RM.mat_vec_len(b, b, Bm, v, hB)))))
      Vec.qvec_eq_trans(RM.mat_vec(ZZ.mat_kron(A, Bm), uv), ZZ.vec_kron(RM.mat_vec(A, u), RM.mat_vec(Bm, v)), RM.mat_vec(Mat.mat_mul(ab, P1, P2), uv), ZZ.mat_vec_kron(a, b, A, Bm, u, v, ZZ.shape_all(a, a, A, hA), ZZ.shape_all(b, b, Bm, hB), hu, hv), Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_mul(ab, P1, P2), uv), ZZ.vec_kron(RM.mat_vec(A, u), RM.mat_vec(Bm, v)), hR))),
    Unit{}, ZZ.mat_kron_shape(n1, n1, n2, n2, W1, W2, hW1, hW2), Mat.mat_shape_mul(n12, n12, n12, M1, M2, hM1, hM2))
  Vec.qvec_eq_trans(RM.mat_vec(ZZ.mat_kron(W1, W2), x), RM.mat_vec(Mat.mat_mul(n12, M1, M2), x), RM.mat_vec(M1, RM.mat_vec(M2, x)), RM.mat_vec_congr(ZZ.mat_kron(W1, W2), Mat.mat_mul(n12, M1, M2), x, x, hfac, Vec.qvec_eq_refl(x)), RM.mat_vec_mul_assoc(n12, n12, n12, M1, M2, x, hM1, hM2, hx))

def qdot_lift_cloud_perp_zero(+n1: Nat, +n2: Nat, +h: Vec.QVec(), +f: Vec.QVec(), +hn2: N.NatLe(1n, n2), +hh: {RM.vec_len(h) == n1 : Nat}, +hf: {RM.vec_len(f) == N.nat_mul(n1, n2) : Nat}) -> B.Q.eq(Vec.qdot(RM.vec_lift(n2, h), RM.cloud_perp(n1, n2, f)), B.Q.zero()):
  +lh = RM.vec_lift(n2, h); +fp = RM.cloud_par(n1, n2, f); +fb = RM.vec_avg(n1, n2, f); +qn2 = N.q_of_nat(n2)
  +hl = Equal.trans(Nat, RM.vec_len(f), N.nat_mul(n1, n2), RM.vec_len(fp), hf, Equal.sym(Nat, RM.vec_len(fp), N.nat_mul(n1, n2), RM.cloud_par_len(n1, n2, f)))
  +h2 = B.Q.eq_trans(Vec.qdot(lh, fp), B.Q.mul(qn2, Vec.qdot(h, RM.vec_avg(n1, n2, fp))), B.Q.mul(qn2, Vec.qdot(h, fb)),
    RM.qdot_lift_eq_d_qdot_avg(n1, n2, h, fp, hn2, hh, RM.cloud_par_len(n1, n2, f)), B.Q.mul_congr_r(qn2, Vec.qdot(h, RM.vec_avg(n1, n2, fp)), Vec.qdot(h, fb), Vec.qdot_congr(h, h, RM.vec_avg(n1, n2, fp), fb, Vec.qvec_eq_refl(h), RM.vec_avg_lift(n1, n2, fb, hn2, RM.vec_avg_len(n1, n2, f)))))
  B.Q.eq_trans(Vec.qdot(lh, RM.cloud_perp(n1, n2, f)), B.Q.sub(Vec.qdot(lh, f), Vec.qdot(lh, fp)), B.Q.zero(), RM.qdot_sub_r(lh, f, fp, hl),
    B.Q.sub_eq_zero_of_eq(Vec.qdot(lh, f), Vec.qdot(lh, fp), B.Q.eq_trans(Vec.qdot(lh, f), B.Q.mul(qn2, Vec.qdot(h, fb)), Vec.qdot(lh, fp), RM.qdot_lift_eq_d_qdot_avg(n1, n2, h, f, hn2, hh, hf), B.Q.eq_sym(Vec.qdot(lh, fp), B.Q.mul(qn2, Vec.qdot(h, fb)), h2))))

def tensor_spectral_bound(~G1: RM.RotGraph, ~G2: RM.RotGraph, ~s: B.Q, ~hs_nn: B.Q.nonneg(s),
  ~h1: RM.HasSpectralBound(RM.RotGraph.n(G1), RM.RotGraph.W(G1), s), ~h2: RM.HasSpectralBound(RM.RotGraph.n(G2), RM.RotGraph.W(G2), s)) ->
  RM.HasSpectralBound(RM.RotGraph.n(rot_tensor(~G1, ~G2)), RM.RotGraph.W(rot_tensor(~G1, ~G2)), s):
  +f => hf0 => horth =>
    +hf = hf0; +n1 = RM.RotGraph.n(G1); +n2 = RM.RotGraph.n(G2); +hn2 = RM.RotGraph.hn(G2); +n12 = N.nat_mul(n1, n2); +qn2 = N.q_of_nat(n2)
    +W1 = RM.RotGraph.W(G1); +W2 = RM.RotGraph.W(G2); +hW1 = RM.RotGraph.hW_shape(G1); +hW2 = RM.RotGraph.hW_shape(G2); +Wt = ZZ.mat_kron(W1, W2)
    +M1 = ZZ.mat_kron(W1, Mat.mat_id(n2)); +M2 = ZZ.zz_B_tilde(n1, W2); +hM1 = ZZ.mat_kron_shape(n1, n1, n2, n2, W1, Mat.mat_id(n2), hW1, Mat.mat_shape_id(n2)); +hM2 = ZZ.mat_kron_shape(n1, n1, n2, n2, Mat.mat_id(n1), W2, Mat.mat_shape_id(n1), hW2)
    +hM1s = ZZ.mat_kron_sym(n1, n2, W1, Mat.mat_id(n2), hW1, Mat.mat_shape_id(n2), RM.rot_W_sym(~G1), ZZ.mat_transpose_id(n2)); +hM2s = ZZ.mat_kron_sym(n1, n2, Mat.mat_id(n1), W2, Mat.mat_shape_id(n1), hW2, ZZ.mat_transpose_id(n1), RM.rot_W_sym(~G2))
    +fb = RM.vec_avg(n1, n2, f); +hfb = RM.vec_avg_len(n1, n2, f); +fp = RM.cloud_par(n1, n2, f); +fq = RM.cloud_perp(n1, n2, f); +hfp = RM.cloud_par_len(n1, n2, f)
    +hfq = Equal.trans(Nat, RM.vec_len(fq), RM.vec_len(f), n12, Vec.qvec_sub_len(f, fp, Equal.trans(Nat, RM.vec_len(f), n12, RM.vec_len(fp), hf, Equal.sym(Nat, RM.vec_len(fp), n12, hfp))), hf)
    +W1fb = RM.mat_vec(W1, fb); +hW1fb = RM.mat_vec_len(n1, n1, W1, fb, hW1); +u = RM.vec_lift(n2, W1fb); +v = RM.mat_vec(M1, RM.mat_vec(M2, fq))
    +hu = RM.vec_lift_len_of(n1, n2, W1fb, hW1fb); +hv = RM.mat_vec_len(n12, n12, M1, RM.mat_vec(M2, fq), hM1)
    # Step 1: `W_tens f == u + v`, where `u = lift(W1 f_bar)` and `v = M1 (M2 f_perp)`.
    +hWt_fp = Vec.qvec_eq_t3(RM.mat_vec(Wt, fp), RM.mat_vec(M1, RM.mat_vec(M2, fp)), RM.mat_vec(M1, fp), u, tensor_W_factor(~G1, ~G2, fp, hfp),
      RM.mat_vec_congr(M1, M1, RM.mat_vec(M2, fp), fp, Mat.mat_eq_refl(M1), ZZ.diag_blocks_lift_fix(n1, n2, W2, hW2, RM.rot_W_preserves_ones(~G2), fb, hfb)), ZZ.mat_vec_kron_id_r_lift(n1, n2, W1, hW1, fb, hfb))
    +hWuv = Vec.qvec_eq_t3(RM.mat_vec(Wt, f), RM.mat_vec(Wt, Vec.qvec_add(fp, fq)), Vec.qvec_add(RM.mat_vec(Wt, fp), RM.mat_vec(Wt, fq)), Vec.qvec_add(u, v),
      RM.mat_vec_congr(Wt, Wt, f, Vec.qvec_add(fp, fq), Mat.mat_eq_refl(Wt), RM.cloud_decomp(n1, n2, f, hf)), RM.mat_vec_add(Wt, fp, fq, Equal.trans(Nat, RM.vec_len(fp), n12, RM.vec_len(fq), hfp, Equal.sym(Nat, RM.vec_len(fq), n12, hfq))),
      Vec.qvec_add_congr(RM.mat_vec(Wt, fp), u, RM.mat_vec(Wt, fq), v, hWt_fp, tensor_W_factor(~G1, ~G2, fq, hfq)))
    # Step 2: `||u||^2 <= s * ||f_par||^2`.
    +hu_le = B.Q.le_rw(B.Q.mul(RM.norm_sq(W1fb), qn2), RM.norm_sq(u), B.Q.mul(B.Q.mul(s, RM.norm_sq(fb)), qn2), B.Q.mul(s, RM.norm_sq(fp)),
      B.Q.eq_trans(B.Q.mul(RM.norm_sq(W1fb), qn2), B.Q.mul(qn2, RM.norm_sq(W1fb)), RM.norm_sq(u), B.Q.mul_comm(RM.norm_sq(W1fb), qn2), B.Q.eq_sym(RM.norm_sq(u), B.Q.mul(qn2, RM.norm_sq(W1fb)), RM.norm_sq_lift(n1, n2, W1fb, hn2, hW1fb))),
      B.Q.eq_trans(B.Q.mul(B.Q.mul(s, RM.norm_sq(fb)), qn2), B.Q.mul(s, B.Q.mul(qn2, RM.norm_sq(fb))), B.Q.mul(s, RM.norm_sq(fp)),
        R.Ring.q_eq({Con{s, Con{RM.norm_sq(fb), Con{qn2, Nil{}}}} : R.QEnv()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{1}}}, {==}), B.Q.mul_congr_r(s, B.Q.mul(qn2, RM.norm_sq(fb)), RM.norm_sq(fp), B.Q.eq_sym(RM.norm_sq(fp), B.Q.mul(qn2, RM.norm_sq(fb)), RM.cloud_par_norm_sq(n1, n2, f, hn2)))),
      B.Q.le_mul_nonneg(RM.norm_sq(W1fb), B.Q.mul(s, RM.norm_sq(fb)), qn2, h1(fb, hfb, RM.cloud_avg_orth_const(n1, n2, f, hn2, hf, horth)), B.Q.le_of_lt(B.Q.zero(), qn2, N.q_of_nat_pos(n2, hn2))))
    # Step 3: `||v||^2 <= s * ||f_perp||^2`.
    +hv_le = B.Q.le_trans(RM.norm_sq(v), RM.norm_sq(RM.mat_vec(M2, fq)), B.Q.mul(s, RM.norm_sq(fq)), kron_W_id_contraction(~G1, n2, RM.mat_vec(M2, fq), RM.mat_vec_len(n12, n12, M2, fq, hM2)), ZZ.B_tilde_perp_bound(~G2, ~s, ~h2, n1, f, hf))
    # Step 4: `<u, v> == 0` -> Pythagoras gives `||W_tens f||^2 == ||u||^2 + ||v||^2 <= s * ||f||^2`.
    +W12fb = RM.mat_vec(W1, W1fb); +lW12 = RM.vec_lift(n2, W12fb); +hlW12 = RM.vec_lift_len_of(n1, n2, W12fb, RM.mat_vec_len(n1, n1, W1, W1fb, hW1))
    +horth_uv = B.Q.eq_t3(Vec.qdot(u, v), Vec.qdot(lW12, RM.mat_vec(M2, fq)), Vec.qdot(lW12, fq), B.Q.zero(),
      B.Q.eq_trans(Vec.qdot(u, v), Vec.qdot(RM.mat_vec(M1, u), RM.mat_vec(M2, fq)), Vec.qdot(lW12, RM.mat_vec(M2, fq)), ZZ.mat_self_adjoint_of_sym(n12, M1, hM1, hM1s, u, RM.mat_vec(M2, fq), hu, RM.mat_vec_len(n12, n12, M2, fq, hM2)), Vec.qdot_congr(RM.mat_vec(M1, u), lW12, RM.mat_vec(M2, fq), RM.mat_vec(M2, fq), ZZ.mat_vec_kron_id_r_lift(n1, n2, W1, hW1, W1fb, hW1fb), Vec.qvec_eq_refl(RM.mat_vec(M2, fq)))),
      B.Q.eq_trans(Vec.qdot(lW12, RM.mat_vec(M2, fq)), Vec.qdot(RM.mat_vec(M2, lW12), fq), Vec.qdot(lW12, fq), ZZ.mat_self_adjoint_of_sym(n12, M2, hM2, hM2s, lW12, fq, hlW12, hfq), Vec.qdot_congr(RM.mat_vec(M2, lW12), lW12, fq, fq, ZZ.diag_blocks_lift_fix(n1, n2, W2, hW2, RM.rot_W_preserves_ones(~G2), W12fb, RM.mat_vec_len(n1, n1, W1, W1fb, hW1)), Vec.qvec_eq_refl(fq))),
      qdot_lift_cloud_perp_zero(n1, n2, W12fb, f, hn2, RM.mat_vec_len(n1, n1, W1, W1fb, hW1), hf))
    B.Q.le_rw(B.Q.add(RM.norm_sq(u), RM.norm_sq(v)), RM.norm_sq(RM.mat_vec(Wt, f)), B.Q.add(B.Q.mul(s, RM.norm_sq(fp)), B.Q.mul(s, RM.norm_sq(fq))), B.Q.mul(s, RM.norm_sq(f)),
      B.Q.eq_sym(RM.norm_sq(RM.mat_vec(Wt, f)), B.Q.add(RM.norm_sq(u), RM.norm_sq(v)), B.Q.eq_trans(RM.norm_sq(RM.mat_vec(Wt, f)), RM.norm_sq(Vec.qvec_add(u, v)), B.Q.add(RM.norm_sq(u), RM.norm_sq(v)), RM.norm_sq_congr(RM.mat_vec(Wt, f), Vec.qvec_add(u, v), hWuv), RM.norm_sq_add_orth(n12, u, v, hu, hv, horth_uv))),
      B.Q.eq_trans(B.Q.add(B.Q.mul(s, RM.norm_sq(fp)), B.Q.mul(s, RM.norm_sq(fq))), B.Q.mul(s, B.Q.add(RM.norm_sq(fp), RM.norm_sq(fq))), B.Q.mul(s, RM.norm_sq(f)),
        B.Q.eq_sym(B.Q.mul(s, B.Q.add(RM.norm_sq(fp), RM.norm_sq(fq))), B.Q.add(B.Q.mul(s, RM.norm_sq(fp)), B.Q.mul(s, RM.norm_sq(fq))), B.Q.mul_add(s, RM.norm_sq(fp), RM.norm_sq(fq))),
        B.Q.mul_congr_r(s, B.Q.add(RM.norm_sq(fp), RM.norm_sq(fq)), RM.norm_sq(f), B.Q.eq_sym(RM.norm_sq(f), B.Q.add(RM.norm_sq(fp), RM.norm_sq(fq)), RM.cloud_pythagoras(n1, n2, f, hn2, hf)))),
      B.Q.le_add_le(RM.norm_sq(u), B.Q.mul(s, RM.norm_sq(fp)), RM.norm_sq(v), B.Q.mul(s, RM.norm_sq(fq)), hu_le, hv_le))
