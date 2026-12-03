import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./vectors.bend as Vec
import ./matrices.bend as Mat
import ./rotation_maps.bend as RM

# ============================================================================
# Pure-Rational Zig-Zag Graph Product (`categories/zig_zag.bend`)
# Layer 2b of the 5-category constant-degree expander pipeline:
#   - `rot_zigzag_step(~H, G, hdim)` / `rot_zigzag(~G, ~H, hdim) : RM.RotGraph`
#     of size `n * m`, degree `d * d`, walk `W_zz = B_tilde * A_G * B_tilde`,
#     and symmetric orthogonal involution `A_hat_zz = P_H * Q_G * P_H`.
#   - `zigzag_spectral_bound_step` / `zigzag_spectral_bound`:
#     `s(G (z) H) <= 2 * (sG + sH)` over Q (ZERO square roots).
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
# ============================================================================

# --- 0. List & Matrix Extensionality Helpers ---

def app_cong(A: Data, +x1: List<&2, A>, +x2: List<&2, A>, +y1: List<&2, A>, +y2: List<&2, A>, hx: {x1 == x2 : List<&2, A>}, hy: {y1 == y2 : List<&2, A>}) -> {Vec.list_append(A, x1, y1) == Vec.list_append(A, x2, y2) : List<&2, A>}:
  Equal.trans(List<&2, A>, Vec.list_append(A, x1, y1), Vec.list_append(A, x2, y1), Vec.list_append(A, x2, y2), Equal.cong(List<&2, A>, List<&2, A>, s => Vec.list_append(A, s, y1), x1, x2, hx), Equal.cong(List<&2, A>, List<&2, A>, s => Vec.list_append(A, x2, s), y1, y2, hy))
def shape_rows(+r: Nat, +c: Nat, +M: Vec.QMat(), h: Mat.mat_shape(r, c, M)) -> {Vec.list_len(Vec.QVec(), M) == r : Nat}:
  match h:
    case B.AndIntro{hr, _}: hr
def shape_all(+r: Nat, +c: Nat, +M: Vec.QMat(), h: Mat.mat_shape(r, c, M)) -> Vec.AllLen(c, M):
  match h:
    case B.AndIntro{_, ha}: ha
def list_append_assoc(A: Data, +xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) -> {Vec.list_append(A, Vec.list_append(A, xs, ys), zs) == Vec.list_append(A, xs, Vec.list_append(A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}: Equal.cong(List<&2, A>, List<&2, A>, s => Con{h, s}, Vec.list_append(A, Vec.list_append(A, t, ys), zs), Vec.list_append(A, t, Vec.list_append(A, ys, zs)), list_append_assoc(A, t, ys, zs))
def qvec_eq_append(+u1: Vec.QVec(), +u2: Vec.QVec(), +v1: Vec.QVec(), +v2: Vec.QVec(), hu: Vec.qvec_eq(u1, u2), hv: Vec.qvec_eq(v1, v2)) -> Vec.qvec_eq(Vec.list_append(B.Q, u1, v1), Vec.list_append(B.Q, u2, v2)):
  match u1 u2 hu:
    case Nil{} Nil{} _: hv
    case Nil{} Con{_, _} e: B.Empty.elim(Vec.qvec_eq(v1, Vec.list_append(B.Q, u2, v2)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(Vec.qvec_eq(Vec.list_append(B.Q, u1, v1), v2), e)
    case Con{_, +t1} Con{_, +t2} B.AndIntro{hh, ht}: B.AndIntro{hh, qvec_eq_append(t1, t2, v1, v2, ht, hv)}
def mat_eq_append(+A1: Vec.QMat(), +A2: Vec.QMat(), +B1: Vec.QMat(), +B2: Vec.QMat(), hA: Mat.mat_eq(A1, A2), hB: Mat.mat_eq(B1, B2)) -> Mat.mat_eq(Vec.list_append(Vec.QVec(), A1, B1), Vec.list_append(Vec.QVec(), A2, B2)):
  match A1 A2 hA:
    case Nil{} Nil{} _: hB
    case Nil{} Con{_, _} e: B.Empty.elim(Mat.mat_eq(B1, Vec.list_append(Vec.QVec(), A2, B2)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(Mat.mat_eq(Vec.list_append(Vec.QVec(), A1, B1), B2), e)
    case Con{_, +t1} Con{_, +t2} B.AndIntro{hh, ht}: B.AndIntro{hh, mat_eq_append(t1, t2, B1, B2, ht, hB)}
def all_zero_append(+xs: Vec.QVec(), +ys: Vec.QVec(), h1: Vec.AllZero(xs), h2: Vec.AllZero(ys)) -> Vec.AllZero(Vec.list_append(B.Q, xs, ys)):
  match xs h1:
    case Nil{} _: h2
    case Con{_, +t} B.AndIntro{hx, ht}: B.AndIntro{hx, all_zero_append(t, ys, ht, h2)}
def qvec_scale_one(+v: Vec.QVec()) -> Vec.qvec_eq(Vec.qvec_scale(B.Q.one(), v), v):
  match v:
    case Nil{}: Unit{}
    case Con{+x, +xs}: B.AndIntro{B.Q.mul_one_l(x), qvec_scale_one(xs)}
def qvec_scale_const(+a: B.Q, +d: Nat) -> Vec.qvec_eq(Vec.qvec_scale(a, RM.vec_ones(d)), RM.vec_const(d, a)):
  match d:
    case 0n: Unit{}
    case 1n+d1: B.AndIntro{B.Q.mul_one_r(a), qvec_scale_const(a, d1)}
def mat_vec_append(+A: Vec.QMat(), +Bm: Vec.QMat(), +v: Vec.QVec()) -> {RM.mat_vec(Vec.list_append(Vec.QVec(), A, Bm), v) == Vec.list_append(B.Q, RM.mat_vec(A, v), RM.mat_vec(Bm, v)) : Vec.QVec()}:
  match A:
    case Nil{}: {==}
    case Con{+r, +t}: Equal.cong(Vec.QVec(), Vec.QVec(), s => Con{Vec.qdot(r, v), s}, RM.mat_vec(Vec.list_append(Vec.QVec(), t, Bm), v), Vec.list_append(B.Q, RM.mat_vec(t, v), RM.mat_vec(Bm, v)), mat_vec_append(t, Bm, v))

# Generic extensionality via `qdot` / `mat_vec` (closed template `~E: Data` + runtime `+e: E`).
def qvec_eq_of_qdot(+u: Vec.QVec(), +v: Vec.QVec(), +hl: {RM.vec_len(u) == RM.vec_len(v) : Nat}, hdot: B.Q.eq(Vec.qdot(Vec.qvec_sub(u, v), u), Vec.qdot(Vec.qvec_sub(u, v), v))) -> Vec.qvec_eq(u, v):
  +df = Vec.qvec_sub(u, v)
  RM.qvec_eq_of_sub_all_zero(u, v, hl, Vec.qdot_self_zero_imp_all_zero(df,
    B.Q.eq_trans(RM.norm_sq(df), B.Q.sub(Vec.qdot(df, u), Vec.qdot(df, v)), B.Q.zero(), RM.qdot_sub_r(df, u, v, hl), B.Q.sub_eq_zero_of_eq(Vec.qdot(df, u), Vec.qdot(df, v), hdot))))
def mat_t_vec_eq_of_mat_vec(~E: Data, ~r: @+e: E -> Nat, ~c: @+e: E -> Nat, ~A: @+e: E -> Vec.QMat(), ~Bm: @+e: E -> Vec.QMat(),
  ~hf: @+e: E -> @+v: Vec.QVec() -> {RM.vec_len(v) == c(e) : Nat} -> Vec.qvec_eq(RM.mat_vec(A(e), v), RM.mat_vec(Bm(e), v)),
  +e: E, +hA: Mat.mat_shape(r(e), c(e), A(e)), +hB: Mat.mat_shape(r(e), c(e), Bm(e)), +u: Vec.QVec(), +hu: {RM.vec_len(u) == r(e) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(Mat.mat_transpose(c(e), A(e)), u), RM.mat_vec(Mat.mat_transpose(c(e), Bm(e)), u)):
  +rr = r(e); +cc = c(e); +Ae = A(e); +Be = Bm(e); +At = Mat.mat_transpose(cc, Ae); +Bt = Mat.mat_transpose(cc, Be)
  +hAt = Mat.mat_shape_transpose(rr, cc, Ae, hA); +hBt = Mat.mat_shape_transpose(rr, cc, Be, hB)
  +a = RM.mat_vec(At, u); +b = RM.mat_vec(Bt, u); +ha = RM.mat_vec_len(cc, rr, At, u, hAt); +hb = RM.mat_vec_len(cc, rr, Bt, u, hBt)
  +hl = Equal.trans(Nat, RM.vec_len(a), cc, RM.vec_len(b), ha, Equal.sym(Nat, RM.vec_len(b), cc, hb))
  +df = Vec.qvec_sub(a, b); +hdf = Equal.trans(Nat, RM.vec_len(df), RM.vec_len(a), cc, Vec.qvec_sub_len(a, b, hl), ha)
  +h1 = B.Q.eq_trans(Vec.qdot(df, a), Vec.qdot(RM.mat_vec(Mat.mat_transpose(rr, At), df), u), Vec.qdot(RM.mat_vec(Ae, df), u), RM.mat_vec_adjoint(cc, rr, At, df, u, hAt, hdf, hu),
    Vec.qdot_congr(RM.mat_vec(Mat.mat_transpose(rr, At), df), RM.mat_vec(Ae, df), u, u, RM.mat_vec_congr(Mat.mat_transpose(rr, At), Ae, df, df, Mat.mat_transpose_involutive(rr, cc, Ae, hA), Vec.qvec_eq_refl(df)), Vec.qvec_eq_refl(u)))
  +h2 = B.Q.eq_trans(Vec.qdot(df, b), Vec.qdot(RM.mat_vec(Mat.mat_transpose(rr, Bt), df), u), Vec.qdot(RM.mat_vec(Be, df), u), RM.mat_vec_adjoint(cc, rr, Bt, df, u, hBt, hdf, hu),
    Vec.qdot_congr(RM.mat_vec(Mat.mat_transpose(rr, Bt), df), RM.mat_vec(Be, df), u, u, RM.mat_vec_congr(Mat.mat_transpose(rr, Bt), Be, df, df, Mat.mat_transpose_involutive(rr, cc, Be, hB), Vec.qvec_eq_refl(df)), Vec.qvec_eq_refl(u)))
  qvec_eq_of_qdot(a, b, hl, B.Q.eq_t3(Vec.qdot(df, a), Vec.qdot(RM.mat_vec(Ae, df), u), Vec.qdot(RM.mat_vec(Be, df), u), Vec.qdot(df, b), h1,
    Vec.qdot_congr(RM.mat_vec(Ae, df), RM.mat_vec(Be, df), u, u, hf(e, df, hdf), Vec.qvec_eq_refl(u)), B.Q.eq_sym(Vec.qdot(df, b), Vec.qdot(RM.mat_vec(Be, df), u), h2)))
def mat_mul_t_eq_of_vec(~E: Data, ~r: @+e: E -> Nat, ~c: @+e: E -> Nat, ~A: @+e: E -> Vec.QMat(), ~Bm: @+e: E -> Vec.QMat(),
  ~hf: @+e: E -> @+v: Vec.QVec() -> {RM.vec_len(v) == c(e) : Nat} -> Vec.qvec_eq(RM.mat_vec(A(e), v), RM.mat_vec(Bm(e), v)),
  +e: E, +hA: Mat.mat_shape(r(e), c(e), A(e)), +hB: Mat.mat_shape(r(e), c(e), Bm(e)), +rows: Vec.QMat(), hall: Vec.AllLen(r(e), rows)) ->
  Mat.mat_eq(Mat.mat_mul_t(rows, Mat.mat_transpose(c(e), A(e))), Mat.mat_mul_t(rows, Mat.mat_transpose(c(e), Bm(e)))):
  match rows hall:
    case Nil{} _: Unit{}
    case Con{+row, +rest} B.AndIntro{hrow, hrest}:
      +At = Mat.mat_transpose(c(e), A(e)); +Bt = Mat.mat_transpose(c(e), Bm(e))
      B.AndIntro{Vec.qvec_eq_t3(Mat.mat_mul_row(row, At), RM.mat_vec(At, row), RM.mat_vec(Bt, row), Mat.mat_mul_row(row, Bt), RM.mat_mul_row_eq_mat_vec(row, At),
        mat_t_vec_eq_of_mat_vec(~E, ~r, ~c, ~A, ~Bm, ~hf, e, hA, hB, row, hrow), Vec.qvec_eq_sym(Mat.mat_mul_row(row, Bt), RM.mat_vec(Bt, row), RM.mat_mul_row_eq_mat_vec(row, Bt))),
        mat_mul_t_eq_of_vec(~E, ~r, ~c, ~A, ~Bm, ~hf, e, hA, hB, rest, hrest)}
def mat_eq_of_mat_vec(~E: Data, ~r: @+e: E -> Nat, ~c: @+e: E -> Nat, ~A: @+e: E -> Vec.QMat(), ~Bm: @+e: E -> Vec.QMat(),
  ~hf: @+e: E -> @+v: Vec.QVec() -> {RM.vec_len(v) == c(e) : Nat} -> Vec.qvec_eq(RM.mat_vec(A(e), v), RM.mat_vec(Bm(e), v)),
  +e: E, +hA: Mat.mat_shape(r(e), c(e), A(e)), +hB: Mat.mat_shape(r(e), c(e), Bm(e))) -> Mat.mat_eq(A(e), Bm(e)):
  +rr = r(e); +cc = c(e); +Ae = A(e); +Be = Bm(e); +I = Mat.mat_id(rr)
  Mat.mat_eq_trans(Ae, Mat.mat_mul(cc, I, Ae), Be, Mat.mat_eq_sym(Mat.mat_mul(cc, I, Ae), Ae, RM.mat_mul_id_l(rr, cc, Ae, hA)),
    Mat.mat_eq_trans(Mat.mat_mul(cc, I, Ae), Mat.mat_mul(cc, I, Be), Be, mat_mul_t_eq_of_vec(~E, ~r, ~c, ~A, ~Bm, ~hf, e, hA, hB, I, shape_all(rr, rr, I, Mat.mat_shape_id(rr))), RM.mat_mul_id_l(rr, cc, Be, hB)))
def mat_sym_of_self_adjoint(~E: Data, ~n: @+e: E -> Nat, ~M: @+e: E -> Vec.QMat(), ~hM: @+e: E -> Mat.mat_shape(n(e), n(e), M(e)),
  ~hsa: @+e: E -> @+u: Vec.QVec() -> @+v: Vec.QVec() -> {RM.vec_len(u) == n(e) : Nat} -> {RM.vec_len(v) == n(e) : Nat} -> B.Q.eq(Vec.qdot(u, RM.mat_vec(M(e), v)), Vec.qdot(RM.mat_vec(M(e), u), v)),
  +e: E) -> Mat.mat_eq(Mat.mat_transpose(n(e), M(e)), M(e)):
  mat_eq_of_mat_vec(~E, ~n, ~n, ~(+x => Mat.mat_transpose(n(x), M(x))), ~M, ~(+x => +g => +hg =>
    +nn = n(x); +Mx = M(x); +hMx = hM(x); +Mt = Mat.mat_transpose(nn, Mx); +hMt = Mat.mat_shape_transpose(nn, nn, Mx, hMx)
    +u = RM.mat_vec(Mt, g); +v = RM.mat_vec(Mx, g); +hu = RM.mat_vec_len(nn, nn, Mt, g, hMt); +hv = RM.mat_vec_len(nn, nn, Mx, g, hMx)
    +hl = Equal.trans(Nat, RM.vec_len(u), nn, RM.vec_len(v), hu, Equal.sym(Nat, RM.vec_len(v), nn, hv))
    +df = Vec.qvec_sub(u, v); +hdf = Equal.trans(Nat, RM.vec_len(df), RM.vec_len(u), nn, Vec.qvec_sub_len(u, v, hl), hu)
    qvec_eq_of_qdot(u, v, hl, B.Q.eq_t3(Vec.qdot(df, u), Vec.qdot(RM.mat_vec(Mat.mat_transpose(nn, Mt), df), g), Vec.qdot(RM.mat_vec(Mx, df), g), Vec.qdot(df, v),
      RM.mat_vec_adjoint(nn, nn, Mt, df, g, hMt, hdf, hg),
      Vec.qdot_congr(RM.mat_vec(Mat.mat_transpose(nn, Mt), df), RM.mat_vec(Mx, df), g, g, RM.mat_vec_congr(Mat.mat_transpose(nn, Mt), Mx, df, df, Mat.mat_transpose_involutive(nn, nn, Mx, hMx), Vec.qvec_eq_refl(df)), Vec.qvec_eq_refl(g)),
      B.Q.eq_sym(Vec.qdot(df, v), Vec.qdot(RM.mat_vec(Mx, df), g), hsa(x, df, g, hdf, hg))))), e, Mat.mat_shape_transpose(n(e), n(e), M(e), hM(e)), hM(e))
def mat_inv_of_mat_vec(~E: Data, ~n: @+e: E -> Nat, ~M: @+e: E -> Vec.QMat(), ~hM: @+e: E -> Mat.mat_shape(n(e), n(e), M(e)),
  ~hinv: @+e: E -> @+v: Vec.QVec() -> {RM.vec_len(v) == n(e) : Nat} -> Vec.qvec_eq(RM.mat_vec(M(e), RM.mat_vec(M(e), v)), v),
  +e: E) -> Mat.mat_eq(Mat.mat_mul(n(e), M(e), M(e)), Mat.mat_id(n(e))):
  mat_eq_of_mat_vec(~E, ~n, ~n, ~(+x => Mat.mat_mul(n(x), M(x), M(x))), ~(+x => Mat.mat_id(n(x))),
    ~(+x => +v => +hv => Vec.qvec_eq_t3(RM.mat_vec(Mat.mat_mul(n(x), M(x), M(x)), v), RM.mat_vec(M(x), RM.mat_vec(M(x), v)), v, RM.mat_vec(Mat.mat_id(n(x)), v),
      RM.mat_vec_mul_assoc(n(x), n(x), n(x), M(x), M(x), v, hM(x), hM(x), hv), hinv(x, v, hv), Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_id(n(x)), v), v, RM.mat_vec_id(n(x), v, hv)))),
    e, Mat.mat_shape_mul(n(e), n(e), n(e), M(e), M(e), hM(e), hM(e)), Mat.mat_shape_id(n(e)))
def mat_self_adjoint_of_sym(+n: Nat, +M: Vec.QMat(), +hM: Mat.mat_shape(n, n, M), +hsym: Mat.mat_eq(Mat.mat_transpose(n, M), M), +u: Vec.QVec(), +v: Vec.QVec(), +hu: {RM.vec_len(u) == n : Nat}, +hv: {RM.vec_len(v) == n : Nat}) ->
  B.Q.eq(Vec.qdot(u, RM.mat_vec(M, v)), Vec.qdot(RM.mat_vec(M, u), v)):
  B.Q.eq_trans(Vec.qdot(u, RM.mat_vec(M, v)), Vec.qdot(RM.mat_vec(Mat.mat_transpose(n, M), u), v), Vec.qdot(RM.mat_vec(M, u), v),
    RM.mat_vec_adjoint(n, n, M, u, v, hM, hu, hv), Vec.qdot_congr(RM.mat_vec(Mat.mat_transpose(n, M), u), RM.mat_vec(M, u), v, v, RM.mat_vec_congr(Mat.mat_transpose(n, M), M, u, u, hsym, Vec.qvec_eq_refl(u)), Vec.qvec_eq_refl(v)))
def mat_vec_inv_of_inv(+n: Nat, +M: Vec.QMat(), +hM: Mat.mat_shape(n, n, M), +hinv: Mat.mat_eq(Mat.mat_mul(n, M, M), Mat.mat_id(n)), +v: Vec.QVec(), +hv: {RM.vec_len(v) == n : Nat}) -> Vec.qvec_eq(RM.mat_vec(M, RM.mat_vec(M, v)), v):
  Vec.qvec_eq_t3(RM.mat_vec(M, RM.mat_vec(M, v)), RM.mat_vec(Mat.mat_mul(n, M, M), v), RM.mat_vec(Mat.mat_id(n), v), v,
    Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_mul(n, M, M), v), RM.mat_vec(M, RM.mat_vec(M, v)), RM.mat_vec_mul_assoc(n, n, n, M, M, v, hM, hM, hv)),
    RM.mat_vec_congr(Mat.mat_mul(n, M, M), Mat.mat_id(n), v, v, hinv, Vec.qvec_eq_refl(v)), RM.mat_vec_id(n, v, hv))
def mat_preserves_norm_sq(+n: Nat, +A: Vec.QMat(), +hA: Mat.mat_shape(n, n, A), +hAs: Mat.mat_eq(Mat.mat_transpose(n, A), A), +hAi: Mat.mat_eq(Mat.mat_mul(n, A, A), Mat.mat_id(n)), +x: Vec.QVec(), +hx: {RM.vec_len(x) == n : Nat}) ->
  B.Q.eq(RM.norm_sq(RM.mat_vec(A, x)), RM.norm_sq(x)):
  B.Q.eq_trans(RM.norm_sq(RM.mat_vec(A, x)), Vec.qdot(RM.mat_vec(A, RM.mat_vec(A, x)), x), RM.norm_sq(x),
    mat_self_adjoint_of_sym(n, A, hA, hAs, RM.mat_vec(A, x), x, RM.mat_vec_len(n, n, A, x, hA), hx), Vec.qdot_congr(RM.mat_vec(A, RM.mat_vec(A, x)), x, x, x, mat_vec_inv_of_inv(n, A, hA, hAi, x, hx), Vec.qvec_eq_refl(x)))
def mat_transpose_id(+n: Nat) -> Mat.mat_eq(Mat.mat_transpose(n, Mat.mat_id(n)), Mat.mat_id(n)):
  mat_sym_of_self_adjoint(~Nat, ~(+k => k), ~(+k => Mat.mat_id(k)), ~(+k => Mat.mat_shape_id(k)),
    ~(+k => +u => +v => +hu => +hv => B.Q.eq_trans(Vec.qdot(u, RM.mat_vec(Mat.mat_id(k), v)), Vec.qdot(u, v), Vec.qdot(RM.mat_vec(Mat.mat_id(k), u), v),
      Vec.qdot_congr(u, u, RM.mat_vec(Mat.mat_id(k), v), v, Vec.qvec_eq_refl(u), RM.mat_vec_id(k, v, hv)),
      Vec.qdot_congr(u, RM.mat_vec(Mat.mat_id(k), u), v, v, Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_id(k), u), u, RM.mat_vec_id(k, u, hu)), Vec.qvec_eq_refl(v)))), n)

# Sandwich symmetry & involution: for symmetric involutions `P, Q`, `P * (Q * P)` is symmetric & involutive.
type SymPair is Data:
  MkSymPair{n: Nat, P: Vec.QMat(), Q: Vec.QMat(), hP: Mat.mat_shape(n, n, P), hQ: Mat.mat_shape(n, n, Q), hPs: Mat.mat_eq(Mat.mat_transpose(n, P), P), hQs: Mat.mat_eq(Mat.mat_transpose(n, Q), Q)}
def SymPair.n(+e: SymPair) -> Nat: MkSymPair{n, _, _, _, _, _, _} = e; n
def SymPair.M(+e: SymPair) -> Vec.QMat(): MkSymPair{+n, +P, +Q, _, _, _, _} = e; Mat.mat_mul(n, P, Mat.mat_mul(n, Q, P))
def SymPair.hM(+e: SymPair) -> Mat.mat_shape(SymPair.n(e), SymPair.n(e), SymPair.M(e)):
  MkSymPair{+n, +P, +Q, +hP, +hQ, _, _} = e; Mat.mat_shape_mul(n, n, n, P, Mat.mat_mul(n, Q, P), hP, Mat.mat_shape_mul(n, n, n, Q, P, hQ, hP))
def sandwich_act(+k: Nat, +Pm: Vec.QMat(), +Qm: Vec.QMat(), +hPm: Mat.mat_shape(k, k, Pm), +hQm: Mat.mat_shape(k, k, Qm), +w: Vec.QVec(), +hw: {RM.vec_len(w) == k : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(Mat.mat_mul(k, Pm, Mat.mat_mul(k, Qm, Pm)), w), RM.mat_vec(Pm, RM.mat_vec(Qm, RM.mat_vec(Pm, w)))):
  +QP = Mat.mat_mul(k, Qm, Pm)
  Vec.qvec_eq_trans(RM.mat_vec(Mat.mat_mul(k, Pm, QP), w), RM.mat_vec(Pm, RM.mat_vec(QP, w)), RM.mat_vec(Pm, RM.mat_vec(Qm, RM.mat_vec(Pm, w))),
    RM.mat_vec_mul_assoc(k, k, k, Pm, QP, w, hPm, Mat.mat_shape_mul(k, k, k, Qm, Pm, hQm, hPm), hw),
    RM.mat_vec_congr(Pm, Pm, RM.mat_vec(QP, w), RM.mat_vec(Qm, RM.mat_vec(Pm, w)), Mat.mat_eq_refl(Pm), RM.mat_vec_mul_assoc(k, k, k, Qm, Pm, w, hQm, hPm, hw)))
def sandwich_sym.sa(+e: SymPair, +u: Vec.QVec(), +v: Vec.QVec(), hu: {RM.vec_len(u) == SymPair.n(e) : Nat}, hv: {RM.vec_len(v) == SymPair.n(e) : Nat}) ->
  B.Q.eq(Vec.qdot(u, RM.mat_vec(SymPair.M(e), v)), Vec.qdot(RM.mat_vec(SymPair.M(e), u), v)):
  match e hu hv:
    case MkSymPair{+k, +Pm, +Qm, +hPm, +hQm, +hPms, +hQms} +hu1 +hv1:
      +PQP = Mat.mat_mul(k, Pm, Mat.mat_mul(k, Qm, Pm)); +Pu = RM.mat_vec(Pm, u); +Pv = RM.mat_vec(Pm, v)
      +hmid = B.Q.eq_t3(Vec.qdot(u, RM.mat_vec(Pm, RM.mat_vec(Qm, Pv))), Vec.qdot(Pu, RM.mat_vec(Qm, Pv)), Vec.qdot(RM.mat_vec(Qm, Pu), Pv), Vec.qdot(RM.mat_vec(Pm, RM.mat_vec(Qm, Pu)), v),
        mat_self_adjoint_of_sym(k, Pm, hPm, hPms, u, RM.mat_vec(Qm, Pv), hu1, RM.mat_vec_len(k, k, Qm, Pv, hQm)),
        mat_self_adjoint_of_sym(k, Qm, hQm, hQms, Pu, Pv, RM.mat_vec_len(k, k, Pm, u, hPm), RM.mat_vec_len(k, k, Pm, v, hPm)),
        mat_self_adjoint_of_sym(k, Pm, hPm, hPms, RM.mat_vec(Qm, Pu), v, RM.mat_vec_len(k, k, Qm, Pu, hQm), hv1))
      B.Q.eq_t3(Vec.qdot(u, RM.mat_vec(PQP, v)), Vec.qdot(u, RM.mat_vec(Pm, RM.mat_vec(Qm, Pv))), Vec.qdot(RM.mat_vec(Pm, RM.mat_vec(Qm, Pu)), v), Vec.qdot(RM.mat_vec(PQP, u), v),
        Vec.qdot_congr(u, u, RM.mat_vec(PQP, v), RM.mat_vec(Pm, RM.mat_vec(Qm, Pv)), Vec.qvec_eq_refl(u), sandwich_act(k, Pm, Qm, hPm, hQm, v, hv1)), hmid,
        Vec.qdot_congr(RM.mat_vec(Pm, RM.mat_vec(Qm, Pu)), RM.mat_vec(PQP, u), v, v, Vec.qvec_eq_sym(RM.mat_vec(PQP, u), RM.mat_vec(Pm, RM.mat_vec(Qm, Pu)), sandwich_act(k, Pm, Qm, hPm, hQm, u, hu1)), Vec.qvec_eq_refl(v)))
def sandwich_sym(+n: Nat, +P: Vec.QMat(), +Q: Vec.QMat(), +hP: Mat.mat_shape(n, n, P), +hQ: Mat.mat_shape(n, n, Q), +hPs: Mat.mat_eq(Mat.mat_transpose(n, P), P), +hQs: Mat.mat_eq(Mat.mat_transpose(n, Q), Q)) ->
  Mat.mat_eq(Mat.mat_transpose(n, Mat.mat_mul(n, P, Mat.mat_mul(n, Q, P))), Mat.mat_mul(n, P, Mat.mat_mul(n, Q, P))):
  mat_sym_of_self_adjoint(~SymPair, ~SymPair.n, ~SymPair.M, ~SymPair.hM, ~sandwich_sym.sa, MkSymPair{n, P, Q, hP, hQ, hPs, hQs})

type InvPair is Data:
  MkInvPair{n: Nat, P: Vec.QMat(), Q: Vec.QMat(), hP: Mat.mat_shape(n, n, P), hQ: Mat.mat_shape(n, n, Q), hPi: Mat.mat_eq(Mat.mat_mul(n, P, P), Mat.mat_id(n)), hQi: Mat.mat_eq(Mat.mat_mul(n, Q, Q), Mat.mat_id(n))}
def InvPair.n(+e: InvPair) -> Nat: MkInvPair{n, _, _, _, _, _, _} = e; n
def InvPair.M(+e: InvPair) -> Vec.QMat(): MkInvPair{+n, +P, +Q, _, _, _, _} = e; Mat.mat_mul(n, P, Mat.mat_mul(n, Q, P))
def InvPair.hM(+e: InvPair) -> Mat.mat_shape(InvPair.n(e), InvPair.n(e), InvPair.M(e)):
  MkInvPair{+n, +P, +Q, +hP, +hQ, _, _} = e; Mat.mat_shape_mul(n, n, n, P, Mat.mat_mul(n, Q, P), hP, Mat.mat_shape_mul(n, n, n, Q, P, hQ, hP))
def sandwich_inv.iv(+e: InvPair, +v: Vec.QVec(), hv: {RM.vec_len(v) == InvPair.n(e) : Nat}) -> Vec.qvec_eq(RM.mat_vec(InvPair.M(e), RM.mat_vec(InvPair.M(e), v)), v):
  match e hv:
    case MkInvPair{+k, +Pm, +Qm, +hPm, +hQm, +hPmi, +hQmi} +hv1:
      +QP = Mat.mat_mul(k, Qm, Pm); +PQP = Mat.mat_mul(k, Pm, QP); +hPQP = Mat.mat_shape_mul(k, k, k, Pm, QP, hPm, Mat.mat_shape_mul(k, k, k, Qm, Pm, hQm, hPm))
      +Pv = RM.mat_vec(Pm, v); +QPv = RM.mat_vec(Qm, Pv); +PQPv = RM.mat_vec(Pm, QPv); +hPv = RM.mat_vec_len(k, k, Pm, v, hPm); +hQPv = RM.mat_vec_len(k, k, Qm, Pv, hQm)
      Vec.qvec_eq_t3(RM.mat_vec(PQP, RM.mat_vec(PQP, v)), RM.mat_vec(Pm, RM.mat_vec(Qm, RM.mat_vec(Pm, PQPv))), RM.mat_vec(Pm, Pv), v,
        Vec.qvec_eq_trans(RM.mat_vec(PQP, RM.mat_vec(PQP, v)), RM.mat_vec(Pm, RM.mat_vec(Qm, RM.mat_vec(Pm, RM.mat_vec(PQP, v)))), RM.mat_vec(Pm, RM.mat_vec(Qm, RM.mat_vec(Pm, PQPv))),
          sandwich_act(k, Pm, Qm, hPm, hQm, RM.mat_vec(PQP, v), RM.mat_vec_len(k, k, PQP, v, hPQP)),
          RM.mat_vec_congr(Pm, Pm, RM.mat_vec(Qm, RM.mat_vec(Pm, RM.mat_vec(PQP, v))), RM.mat_vec(Qm, RM.mat_vec(Pm, PQPv)), Mat.mat_eq_refl(Pm),
            RM.mat_vec_congr(Qm, Qm, RM.mat_vec(Pm, RM.mat_vec(PQP, v)), RM.mat_vec(Pm, PQPv), Mat.mat_eq_refl(Qm), RM.mat_vec_congr(Pm, Pm, RM.mat_vec(PQP, v), PQPv, Mat.mat_eq_refl(Pm), sandwich_act(k, Pm, Qm, hPm, hQm, v, hv1))))),
        RM.mat_vec_congr(Pm, Pm, RM.mat_vec(Qm, RM.mat_vec(Pm, PQPv)), Pv, Mat.mat_eq_refl(Pm),
          Vec.qvec_eq_trans(RM.mat_vec(Qm, RM.mat_vec(Pm, PQPv)), RM.mat_vec(Qm, QPv), Pv,
            RM.mat_vec_congr(Qm, Qm, RM.mat_vec(Pm, PQPv), QPv, Mat.mat_eq_refl(Qm), mat_vec_inv_of_inv(k, Pm, hPm, hPmi, QPv, hQPv)), mat_vec_inv_of_inv(k, Qm, hQm, hQmi, Pv, hPv))),
        mat_vec_inv_of_inv(k, Pm, hPm, hPmi, v, hv1))
def sandwich_inv(+n: Nat, +P: Vec.QMat(), +Q: Vec.QMat(), +hP: Mat.mat_shape(n, n, P), +hQ: Mat.mat_shape(n, n, Q), +hPi: Mat.mat_eq(Mat.mat_mul(n, P, P), Mat.mat_id(n)), +hQi: Mat.mat_eq(Mat.mat_mul(n, Q, Q), Mat.mat_id(n))) ->
  Mat.mat_eq(Mat.mat_mul(n, Mat.mat_mul(n, P, Mat.mat_mul(n, Q, P)), Mat.mat_mul(n, P, Mat.mat_mul(n, Q, P))), Mat.mat_id(n)):
  mat_inv_of_mat_vec(~InvPair, ~InvPair.n, ~InvPair.M, ~InvPair.hM, ~sandwich_inv.iv, MkInvPair{n, P, Q, hP, hQ, hPi, hQi})

# --- 1. Kronecker Product (`mat_kron`), Block-Diagonal (`I_n (x) M`) & Laws ---

def vec_kron(u: Vec.QVec(), +v: Vec.QVec()) -> Vec.QVec():
  match u:
    case Nil{}: Nil{}
    case Con{a, rest}: Vec.list_append(B.Q, Vec.qvec_scale(a, v), vec_kron(rest, v))
def mat_kron_row(+rowA: Vec.QVec(), Bm: Vec.QMat()) -> Vec.QMat():
  match Bm:
    case Nil{}: Nil{}
    case Con{rowB, restB}: Con{vec_kron(rowA, rowB), mat_kron_row(rowA, restB)}
def mat_kron(A: Vec.QMat(), +Bm: Vec.QMat()) -> Vec.QMat():
  match A:
    case Nil{}: Nil{}
    case Con{rowA, restA}: Vec.list_append(Vec.QVec(), mat_kron_row(rowA, Bm), mat_kron(restA, Bm))
def diag_blocks(+n: Nat, +M: Vec.QMat()) -> Vec.QMat(): mat_kron(Mat.mat_id(n), M)
def vec_block_apply(+n: Nat, +c: Nat, +M: Vec.QMat(), +x: Vec.QVec()) -> Vec.QVec():
  match n:
    case 0n: Nil{}
    case 1n+n1: Vec.list_append(B.Q, RM.mat_vec(M, RM.vec_take(c, x)), vec_block_apply(n1, c, M, RM.vec_drop(c, x)))

def vec_kron_len(+u: Vec.QVec(), +v: Vec.QVec()) -> {RM.vec_len(vec_kron(u, v)) == N.nat_mul(RM.vec_len(u), RM.vec_len(v)) : Nat}:
  match u:
    case Nil{}: {==}
    case Con{+a, +rest}: Equal.trans(Nat, RM.vec_len(Vec.list_append(B.Q, Vec.qvec_scale(a, v), vec_kron(rest, v))), Nat.add(RM.vec_len(Vec.qvec_scale(a, v)), RM.vec_len(vec_kron(rest, v))), Nat.add(RM.vec_len(v), N.nat_mul(RM.vec_len(rest), RM.vec_len(v))),
      Vec.list_len_append(B.Q, Vec.qvec_scale(a, v), vec_kron(rest, v)), N.nat_add_cong(RM.vec_len(Vec.qvec_scale(a, v)), RM.vec_len(v), RM.vec_len(vec_kron(rest, v)), N.nat_mul(RM.vec_len(rest), RM.vec_len(v)), Vec.qvec_scale_len(a, v), vec_kron_len(rest, v)))
def vec_kron_len_of(+m: Nat, +n: Nat, +u: Vec.QVec(), +v: Vec.QVec(), hu: {RM.vec_len(u) == m : Nat}, hv: {RM.vec_len(v) == n : Nat}) -> {RM.vec_len(vec_kron(u, v)) == N.nat_mul(m, n) : Nat}:
  N.nat_eq_t3(RM.vec_len(vec_kron(u, v)), N.nat_mul(RM.vec_len(u), RM.vec_len(v)), N.nat_mul(m, RM.vec_len(v)), N.nat_mul(m, n), vec_kron_len(u, v), Equal.cong(Nat, Nat, t => N.nat_mul(t, RM.vec_len(v)), RM.vec_len(u), m, hu), Equal.cong(Nat, Nat, t => N.nat_mul(m, t), RM.vec_len(v), n, hv))
def vec_kron_congr(+u1: Vec.QVec(), +u2: Vec.QVec(), +v1: Vec.QVec(), +v2: Vec.QVec(), hu: Vec.qvec_eq(u1, u2), +hv: Vec.qvec_eq(v1, v2)) -> Vec.qvec_eq(vec_kron(u1, v1), vec_kron(u2, v2)):
  match u1 u2 hu:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Vec.qvec_eq(Nil{}, vec_kron(u2, v2)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(Vec.qvec_eq(vec_kron(u1, v1), Nil{}), e)
    case Con{+a1, +t1} Con{+a2, +t2} B.AndIntro{ha, ht}: qvec_eq_append(Vec.qvec_scale(a1, v1), Vec.qvec_scale(a2, v2), vec_kron(t1, v1), vec_kron(t2, v2), Vec.qvec_scale_congr(a1, a2, v1, v2, ha, hv), vec_kron_congr(t1, t2, v1, v2, ht, hv))
def vec_kron_ones_r(+u: Vec.QVec(), +d: Nat) -> Vec.qvec_eq(vec_kron(u, RM.vec_ones(d)), RM.vec_lift(d, u)):
  match u:
    case Nil{}: Unit{}
    case Con{+a, +rest}: qvec_eq_append(Vec.qvec_scale(a, RM.vec_ones(d)), RM.vec_const(d, a), vec_kron(rest, RM.vec_ones(d)), RM.vec_lift(d, rest), qvec_scale_const(a, d), vec_kron_ones_r(rest, d))
def vec_kron_all_zero_l(+u: Vec.QVec(), +v: Vec.QVec(), hz: Vec.AllZero(u)) -> Vec.AllZero(vec_kron(u, v)):
  match u hz:
    case Nil{} _: Unit{}
    case Con{+a, +rest} B.AndIntro{ha, hr}: all_zero_append(Vec.qvec_scale(a, v), vec_kron(rest, v), Vec.qvec_scale_zero_all_zero(a, v, ha), vec_kron_all_zero_l(rest, v, hr))
def qdot_vec_kron(+u1: Vec.QVec(), +u2: Vec.QVec(), +v1: Vec.QVec(), +v2: Vec.QVec(), hu: {RM.vec_len(u1) == RM.vec_len(u2) : Nat}, +hv: {RM.vec_len(v1) == RM.vec_len(v2) : Nat}) ->
  B.Q.eq(Vec.qdot(vec_kron(u1, v1), vec_kron(u2, v2)), B.Q.mul(Vec.qdot(u1, u2), Vec.qdot(v1, v2))):
  match u1 u2 hu:
    case Nil{} Nil{} _: B.Q.eq_sym(B.Q.mul(B.Q.zero(), Vec.qdot(v1, v2)), B.Q.zero(), B.Q.mul_zero_l(Vec.qdot(v1, v2)))
    case Nil{} Con{_, ys} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.mul(B.Q.zero(), Vec.qdot(v1, v2))), N.nat_zero_ne_succ(RM.vec_len(ys), h0))
    case Con{_, xs} Nil{} h0: B.Empty.elim(B.Q.eq(Vec.qdot(vec_kron(u1, v1), Nil{}), B.Q.mul(B.Q.zero(), Vec.qdot(v1, v2))), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case Con{+a, +as} Con{+b, +bs} h1:
      +hs = N.nat_eq_t3(RM.vec_len(Vec.qvec_scale(a, v1)), RM.vec_len(v1), RM.vec_len(v2), RM.vec_len(Vec.qvec_scale(b, v2)), Vec.qvec_scale_len(a, v1), hv, Equal.sym(Nat, RM.vec_len(Vec.qvec_scale(b, v2)), RM.vec_len(v2), Vec.qvec_scale_len(b, v2)))
      +hh = B.Q.eq_trans(Vec.qdot(Vec.qvec_scale(a, v1), Vec.qvec_scale(b, v2)), B.Q.mul(a, Vec.qdot(v1, Vec.qvec_scale(b, v2))), B.Q.mul(a, B.Q.mul(b, Vec.qdot(v1, v2))),
        Vec.qdot_scale_l(a, v1, Vec.qvec_scale(b, v2)), B.Q.mul_congr_r(a, Vec.qdot(v1, Vec.qvec_scale(b, v2)), B.Q.mul(b, Vec.qdot(v1, v2)), Vec.qdot_scale_r(b, v1, v2)))
      +env = {Con{Vec.qdot(Vec.qvec_scale(a, v1), Vec.qvec_scale(b, v2)), Con{Vec.qdot(vec_kron(as, v1), vec_kron(bs, v2)), Con{a, Con{b, Con{Vec.qdot(as, bs), Con{Vec.qdot(v1, v2), Nil{}}}}}}} : R.QEnv()}
      B.Q.eq_trans(Vec.qdot(vec_kron(Con{a, as}, v1), vec_kron(Con{b, bs}, v2)), B.Q.add(Vec.qdot(Vec.qvec_scale(a, v1), Vec.qvec_scale(b, v2)), Vec.qdot(vec_kron(as, v1), vec_kron(bs, v2))),
        B.Q.mul(B.Q.add(B.Q.mul(a, b), Vec.qdot(as, bs)), Vec.qdot(v1, v2)), Vec.qdot_append(Vec.qvec_scale(a, v1), vec_kron(as, v1), Vec.qvec_scale(b, v2), vec_kron(bs, v2), hs),
        R.Ring.q_eq_ideal(env, R.QAdd{R.QV{0}, R.QV{1}}, R.QMul{R.QAdd{R.QMul{R.QV{2}, R.QV{3}}, R.QV{4}}, R.QV{5}},
          Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QV{2}, R.QMul{R.QV{3}, R.QV{5}}}, hh}, Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{4}, R.QV{5}}, qdot_vec_kron(as, bs, v1, v2, N.nat_succ_inj(RM.vec_len(as), RM.vec_len(bs), h1), hv)}, Nil{}}}, {==}))

def mat_kron_row_shape(+cA: Nat, +rB: Nat, +cB: Nat, +rowA: Vec.QVec(), +Bm: Vec.QMat(), +hrA: {RM.vec_len(rowA) == cA : Nat}, hB: Mat.mat_shape(rB, cB, Bm)) -> Mat.mat_shape(rB, N.nat_mul(cA, cB), mat_kron_row(rowA, Bm)):
  match rB Bm hB:
    case 0n Nil{} _: B.AndIntro{{==}, Unit{}}
    case 0n Con{_, t} B.AndIntro{h0, _}: B.Empty.elim(Mat.mat_shape(0n, N.nat_mul(cA, cB), mat_kron_row(rowA, Bm)), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t), h0))
    case 1n+r1 Nil{} B.AndIntro{h0, _}: B.Empty.elim(Mat.mat_shape(1n+r1, N.nat_mul(cA, cB), Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+rowB, +restB} B.AndIntro{hl, B.AndIntro{hrowB, hrestB}}:
      +ih = mat_kron_row_shape(cA, r1, cB, rowA, restB, hrA, B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), restB), r1, hl), hrestB})
      B.AndIntro{Equal.cong(Nat, Nat, t => 1n+t, Vec.list_len(Vec.QVec(), mat_kron_row(rowA, restB)), r1, shape_rows(r1, N.nat_mul(cA, cB), mat_kron_row(rowA, restB), ih)), B.AndIntro{vec_kron_len_of(cA, cB, rowA, rowB, hrA, hrowB), shape_all(r1, N.nat_mul(cA, cB), mat_kron_row(rowA, restB), ih)}}
def mat_kron_shape(+rA: Nat, +cA: Nat, +rB: Nat, +cB: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), hA: Mat.mat_shape(rA, cA, A), +hB: Mat.mat_shape(rB, cB, Bm)) -> Mat.mat_shape(N.nat_mul(rA, rB), N.nat_mul(cA, cB), mat_kron(A, Bm)):
  match rA A hA:
    case 0n Nil{} _: B.AndIntro{{==}, Unit{}}
    case 0n Con{_, t} B.AndIntro{h0, _}: B.Empty.elim(Mat.mat_shape(0n, N.nat_mul(cA, cB), mat_kron(A, Bm)), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t), h0))
    case 1n+r1 Nil{} B.AndIntro{h0, _}: B.Empty.elim(Mat.mat_shape(N.nat_mul(1n+r1, rB), N.nat_mul(cA, cB), Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+rowA, +restA} B.AndIntro{hl, B.AndIntro{hrowA, hrestA}}:
      +K1 = mat_kron_row(rowA, Bm); +K2 = mat_kron(restA, Bm); +cc = N.nat_mul(cA, cB); +hK1 = mat_kron_row_shape(cA, rB, cB, rowA, Bm, hrowA, hB)
      +hK2 = mat_kron_shape(r1, cA, rB, cB, restA, Bm, B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), restA), r1, hl), hrestA}, hB)
      B.AndIntro{Equal.trans(Nat, Vec.list_len(Vec.QVec(), Vec.list_append(Vec.QVec(), K1, K2)), Nat.add(Vec.list_len(Vec.QVec(), K1), Vec.list_len(Vec.QVec(), K2)), Nat.add(rB, N.nat_mul(r1, rB)),
        Vec.list_len_append(Vec.QVec(), K1, K2), N.nat_add_cong(Vec.list_len(Vec.QVec(), K1), rB, Vec.list_len(Vec.QVec(), K2), N.nat_mul(r1, rB), shape_rows(rB, cc, K1, hK1), shape_rows(N.nat_mul(r1, rB), cc, K2, hK2))),
        Vec.all_len_append(cc, K1, K2, shape_all(rB, cc, K1, hK1), shape_all(N.nat_mul(r1, rB), cc, K2, hK2))}
def mat_kron_row_congr(+r1: Vec.QVec(), +r2: Vec.QVec(), +B1: Vec.QMat(), +B2: Vec.QMat(), +hr: Vec.qvec_eq(r1, r2), hB: Mat.mat_eq(B1, B2)) -> Mat.mat_eq(mat_kron_row(r1, B1), mat_kron_row(r2, B2)):
  match B1 B2 hB:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Mat.mat_eq(Nil{}, mat_kron_row(r2, B2)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(Mat.mat_eq(mat_kron_row(r1, B1), Nil{}), e)
    case Con{+b1, +t1} Con{+b2, +t2} B.AndIntro{hb, ht}: B.AndIntro{vec_kron_congr(r1, r2, b1, b2, hr, hb), mat_kron_row_congr(r1, r2, t1, t2, hr, ht)}
def mat_kron_congr(+A1: Vec.QMat(), +A2: Vec.QMat(), +B1: Vec.QMat(), +B2: Vec.QMat(), hA: Mat.mat_eq(A1, A2), +hB: Mat.mat_eq(B1, B2)) -> Mat.mat_eq(mat_kron(A1, B1), mat_kron(A2, B2)):
  match A1 A2 hA:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Mat.mat_eq(Nil{}, mat_kron(A2, B2)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(Mat.mat_eq(mat_kron(A1, B1), Nil{}), e)
    case Con{+r1, +t1} Con{+r2, +t2} B.AndIntro{hr, ht}: mat_eq_append(mat_kron_row(r1, B1), mat_kron_row(r2, B2), mat_kron(t1, B1), mat_kron(t2, B2), mat_kron_row_congr(r1, r2, B1, B2, hr, hB), mat_kron_congr(t1, t2, B1, B2, ht, hB))
def mat_vec_kron_row(+cA: Nat, +cB: Nat, +rowA: Vec.QVec(), +Bm: Vec.QMat(), +u: Vec.QVec(), +v: Vec.QVec(), +hrA: {RM.vec_len(rowA) == cA : Nat}, +hu: {RM.vec_len(u) == cA : Nat}, +hv: {RM.vec_len(v) == cB : Nat}, hB: Vec.AllLen(cB, Bm)) ->
  Vec.qvec_eq(RM.mat_vec(mat_kron_row(rowA, Bm), vec_kron(u, v)), Vec.qvec_scale(Vec.qdot(rowA, u), RM.mat_vec(Bm, v))):
  match Bm hB:
    case Nil{} _: Unit{}
    case Con{+rowB, +restB} B.AndIntro{hrB, hrestB}:
      B.AndIntro{qdot_vec_kron(rowA, u, rowB, v, Equal.trans(Nat, RM.vec_len(rowA), cA, RM.vec_len(u), hrA, Equal.sym(Nat, RM.vec_len(u), cA, hu)), Equal.trans(Nat, RM.vec_len(rowB), cB, RM.vec_len(v), hrB, Equal.sym(Nat, RM.vec_len(v), cB, hv))), mat_vec_kron_row(cA, cB, rowA, restB, u, v, hrA, hu, hv, hrestB)}
def mat_vec_kron(+cA: Nat, +cB: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), +u: Vec.QVec(), +v: Vec.QVec(), hA: Vec.AllLen(cA, A), +hB: Vec.AllLen(cB, Bm), +hu: {RM.vec_len(u) == cA : Nat}, +hv: {RM.vec_len(v) == cB : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(mat_kron(A, Bm), vec_kron(u, v)), vec_kron(RM.mat_vec(A, u), RM.mat_vec(Bm, v))):
  match A hA:
    case Nil{} _: Unit{}
    case Con{+rowA, +restA} B.AndIntro{hrA, hrestA}:
      Vec.qvec_eq_trans(RM.mat_vec(Vec.list_append(Vec.QVec(), mat_kron_row(rowA, Bm), mat_kron(restA, Bm)), vec_kron(u, v)),
        Vec.list_append(B.Q, RM.mat_vec(mat_kron_row(rowA, Bm), vec_kron(u, v)), RM.mat_vec(mat_kron(restA, Bm), vec_kron(u, v))), vec_kron(RM.mat_vec(Con{rowA, restA}, u), RM.mat_vec(Bm, v)),
        Vec.qvec_eq_of_eq(RM.mat_vec(Vec.list_append(Vec.QVec(), mat_kron_row(rowA, Bm), mat_kron(restA, Bm)), vec_kron(u, v)), Vec.list_append(B.Q, RM.mat_vec(mat_kron_row(rowA, Bm), vec_kron(u, v)), RM.mat_vec(mat_kron(restA, Bm), vec_kron(u, v))), mat_vec_append(mat_kron_row(rowA, Bm), mat_kron(restA, Bm), vec_kron(u, v))),
        qvec_eq_append(RM.mat_vec(mat_kron_row(rowA, Bm), vec_kron(u, v)), Vec.qvec_scale(Vec.qdot(rowA, u), RM.mat_vec(Bm, v)), RM.mat_vec(mat_kron(restA, Bm), vec_kron(u, v)), vec_kron(RM.mat_vec(restA, u), RM.mat_vec(Bm, v)),
          mat_vec_kron_row(cA, cB, rowA, Bm, u, v, hrA, hu, hv, hB), mat_vec_kron(cA, cB, restA, Bm, u, v, hrestA, hB, hu, hv)))
def mat_vec_kron_row_cons(+a: B.Q, +as: Vec.QVec(), +cB: Nat, +Bm: Vec.QMat(), +x0: Vec.QVec(), +xr: Vec.QVec(), hB: Vec.AllLen(cB, Bm), +hx0: {RM.vec_len(x0) == cB : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(mat_kron_row(Con{a, as}, Bm), Vec.list_append(B.Q, x0, xr)), Vec.qvec_add(Vec.qvec_scale(a, RM.mat_vec(Bm, x0)), RM.mat_vec(mat_kron_row(as, Bm), xr))):
  match Bm hB:
    case Nil{} _: Unit{}
    case Con{+rowB, +restB} B.AndIntro{hrB, hrestB}:
      +hl = N.nat_eq_t3(RM.vec_len(Vec.qvec_scale(a, rowB)), RM.vec_len(rowB), cB, RM.vec_len(x0), Vec.qvec_scale_len(a, rowB), hrB, Equal.sym(Nat, RM.vec_len(x0), cB, hx0))
      B.AndIntro{B.Q.eq_trans(Vec.qdot(Vec.list_append(B.Q, Vec.qvec_scale(a, rowB), vec_kron(as, rowB)), Vec.list_append(B.Q, x0, xr)),
        B.Q.add(Vec.qdot(Vec.qvec_scale(a, rowB), x0), Vec.qdot(vec_kron(as, rowB), xr)), B.Q.add(B.Q.mul(a, Vec.qdot(rowB, x0)), Vec.qdot(vec_kron(as, rowB), xr)),
        Vec.qdot_append(Vec.qvec_scale(a, rowB), vec_kron(as, rowB), x0, xr, hl),
        B.Q.add_congr(Vec.qdot(Vec.qvec_scale(a, rowB), x0), B.Q.mul(a, Vec.qdot(rowB, x0)), Vec.qdot(vec_kron(as, rowB), xr), Vec.qdot(vec_kron(as, rowB), xr), Vec.qdot_scale_l(a, rowB, x0), B.Q.eq_refl(Vec.qdot(vec_kron(as, rowB), xr)))),
        mat_vec_kron_row_cons(a, as, cB, restB, x0, xr, hrestB, hx0)}
def mat_vec_kron_row_all_zero(+as: Vec.QVec(), +Bm: Vec.QMat(), +x: Vec.QVec(), +hz: Vec.AllZero(as)) -> Vec.AllZero(RM.mat_vec(mat_kron_row(as, Bm), x)):
  match Bm:
    case Nil{}: Unit{}
    case Con{+r, +t}: B.AndIntro{Vec.qdot_all_zero_l(vec_kron(as, r), x, vec_kron_all_zero_l(as, r, hz)), mat_vec_kron_row_all_zero(as, t, x, hz)}

# Kronecker transpose `(A (x) B)^T == A^T (x) B^T` & mixed-product `(A (x) B)(C (x) D) == (AC) (x) (BD)`.
def mat_hcat(M1: Vec.QMat(), M2: Vec.QMat()) -> Vec.QMat():
  match M1 M2:
    case Nil{} _: Nil{}
    case Con{_, _} Nil{}: Nil{}
    case Con{r1, t1} Con{r2, t2}: Con{Vec.list_append(B.Q, r1, r2), mat_hcat(t1, t2)}
def mat_scale(+a: B.Q, M: Vec.QMat()) -> Vec.QMat():
  match M:
    case Nil{}: Nil{}
    case Con{r, t}: Con{Vec.qvec_scale(a, r), mat_scale(a, t)}
def mat_kron_col(u: Vec.QVec(), +Bm: Vec.QMat()) -> Vec.QMat():
  match u:
    case Nil{}: Nil{}
    case Con{a, us}: Vec.list_append(Vec.QVec(), mat_scale(a, Bm), mat_kron_col(us, Bm))
def mat_hcat_zero(+M1: Vec.QMat(), +M2: Vec.QMat(), hl: {Vec.list_len(Vec.QVec(), M1) == Vec.list_len(Vec.QVec(), M2) : Nat}, h0: Vec.AllLen(0n, M1)) -> {mat_hcat(M1, M2) == M2 : Vec.QMat()}:
  match M1 M2 hl h0:
    case Nil{} Nil{} _ _: {==}
    case Nil{} Con{_, t2} e _: B.Empty.elim({Nil{} == M2 : Vec.QMat()}, N.nat_zero_ne_succ(Vec.list_len(Vec.QVec(), t2), e))
    case Con{_, t1} Nil{} e _: B.Empty.elim({Nil{} == Nil{} : Vec.QMat()}, N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t1), e))
    case Con{Nil{}, +t1} Con{+r2, +t2} e B.AndIntro{_, ht1}: Equal.cong(Vec.QMat(), Vec.QMat(), s => Con{r2, s}, mat_hcat(t1, t2), t2, mat_hcat_zero(t1, t2, N.nat_succ_inj(Vec.list_len(Vec.QVec(), t1), Vec.list_len(Vec.QVec(), t2), e), ht1))
    case Con{Con{_, xs}, _} Con{_, _} _ B.AndIntro{h1, _}: B.Empty.elim({mat_hcat(M1, M2) == M2 : Vec.QMat()}, N.nat_succ_ne_zero(RM.vec_len(xs), h1))
def mat_col0_hcat(+c1: Nat, +M1: Vec.QMat(), +M2: Vec.QMat(), hl: {Vec.list_len(Vec.QVec(), M1) == Vec.list_len(Vec.QVec(), M2) : Nat}, h1: Vec.AllLen(1n+c1, M1)) -> {Vec.mat_col0(mat_hcat(M1, M2)) == Vec.mat_col0(M1) : Vec.QVec()}:
  match M1 M2 hl h1:
    case Nil{} Nil{} _ _: {==}
    case Nil{} Con{_, t2} e _: B.Empty.elim({Nil{} == Nil{} : Vec.QVec()}, N.nat_zero_ne_succ(Vec.list_len(Vec.QVec(), t2), e))
    case Con{_, t1} Nil{} e _: B.Empty.elim({Nil{} == Vec.mat_col0(M1) : Vec.QVec()}, N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t1), e))
    case Con{Nil{}, _} Con{_, _} _ B.AndIntro{h0, _}: B.Empty.elim({Vec.mat_col0(mat_hcat(M1, M2)) == Vec.mat_col0(M1) : Vec.QVec()}, N.nat_zero_ne_succ(c1, h0))
    case Con{Con{+x, _}, +t1} Con{_, +t2} e B.AndIntro{_, ht1}: Equal.cong(Vec.QVec(), Vec.QVec(), s => Con{x, s}, Vec.mat_col0(mat_hcat(t1, t2)), Vec.mat_col0(t1), mat_col0_hcat(c1, t1, t2, N.nat_succ_inj(Vec.list_len(Vec.QVec(), t1), Vec.list_len(Vec.QVec(), t2), e), ht1))
def mat_drop_col0_hcat(+c1: Nat, +M1: Vec.QMat(), +M2: Vec.QMat(), hl: {Vec.list_len(Vec.QVec(), M1) == Vec.list_len(Vec.QVec(), M2) : Nat}, h1: Vec.AllLen(1n+c1, M1)) -> {Vec.mat_drop_col0(mat_hcat(M1, M2)) == mat_hcat(Vec.mat_drop_col0(M1), M2) : Vec.QMat()}:
  match M1 M2 hl h1:
    case Nil{} Nil{} _ _: {==}
    case Nil{} Con{_, t2} e _: B.Empty.elim({Nil{} == Nil{} : Vec.QMat()}, N.nat_zero_ne_succ(Vec.list_len(Vec.QVec(), t2), e))
    case Con{_, t1} Nil{} e _: B.Empty.elim({Nil{} == Nil{} : Vec.QMat()}, N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t1), e))
    case Con{Nil{}, _} Con{_, _} _ B.AndIntro{h0, _}: B.Empty.elim({Vec.mat_drop_col0(mat_hcat(M1, M2)) == mat_hcat(Vec.mat_drop_col0(M1), M2) : Vec.QMat()}, N.nat_zero_ne_succ(c1, h0))
    case Con{Con{_, +xs}, +t1} Con{+r2, +t2} e B.AndIntro{_, ht1}: Equal.cong(Vec.QMat(), Vec.QMat(), s => Con{Vec.list_append(B.Q, xs, r2), s}, Vec.mat_drop_col0(mat_hcat(t1, t2)), mat_hcat(Vec.mat_drop_col0(t1), t2), mat_drop_col0_hcat(c1, t1, t2, N.nat_succ_inj(Vec.list_len(Vec.QVec(), t1), Vec.list_len(Vec.QVec(), t2), e), ht1))
def mat_transpose_hcat(+c1: Nat, +c2: Nat, +M1: Vec.QMat(), +M2: Vec.QMat(), +hl: {Vec.list_len(Vec.QVec(), M1) == Vec.list_len(Vec.QVec(), M2) : Nat}, h1: Vec.AllLen(c1, M1)) ->
  {Mat.mat_transpose(Nat.add(c1, c2), mat_hcat(M1, M2)) == Vec.list_append(Vec.QVec(), Mat.mat_transpose(c1, M1), Mat.mat_transpose(c2, M2)) : Vec.QMat()}:
  match c1 h1:
    case 0n h0: Equal.cong(Vec.QMat(), Vec.QMat(), s => Mat.mat_transpose(c2, s), mat_hcat(M1, M2), M2, mat_hcat_zero(M1, M2, hl, h0))
    case 1n+k +hk:
      +ht = Equal.trans(Vec.QMat(), Mat.mat_transpose(Nat.add(k, c2), Vec.mat_drop_col0(mat_hcat(M1, M2))), Mat.mat_transpose(Nat.add(k, c2), mat_hcat(Vec.mat_drop_col0(M1), M2)),
        Vec.list_append(Vec.QVec(), Mat.mat_transpose(k, Vec.mat_drop_col0(M1)), Mat.mat_transpose(c2, M2)),
        Equal.cong(Vec.QMat(), Vec.QMat(), s => Mat.mat_transpose(Nat.add(k, c2), s), Vec.mat_drop_col0(mat_hcat(M1, M2)), mat_hcat(Vec.mat_drop_col0(M1), M2), mat_drop_col0_hcat(k, M1, M2, hl, hk)),
        mat_transpose_hcat(k, c2, Vec.mat_drop_col0(M1), M2, Equal.trans(Nat, Vec.list_len(Vec.QVec(), Vec.mat_drop_col0(M1)), Vec.list_len(Vec.QVec(), M1), Vec.list_len(Vec.QVec(), M2), Vec.mat_drop_col0_len(M1), hl), Vec.mat_drop_col0_all_len(k, M1, hk)))
      Equal.trans(Vec.QMat(), Con{Vec.mat_col0(mat_hcat(M1, M2)), Mat.mat_transpose(Nat.add(k, c2), Vec.mat_drop_col0(mat_hcat(M1, M2)))},
        Con{Vec.mat_col0(M1), Mat.mat_transpose(Nat.add(k, c2), Vec.mat_drop_col0(mat_hcat(M1, M2)))}, Con{Vec.mat_col0(M1), Vec.list_append(Vec.QVec(), Mat.mat_transpose(k, Vec.mat_drop_col0(M1)), Mat.mat_transpose(c2, M2))},
        Equal.cong(Vec.QVec(), Vec.QMat(), s => Con{s, Mat.mat_transpose(Nat.add(k, c2), Vec.mat_drop_col0(mat_hcat(M1, M2)))}, Vec.mat_col0(mat_hcat(M1, M2)), Vec.mat_col0(M1), mat_col0_hcat(k, M1, M2, hl, hk)),
        Equal.cong(Vec.QMat(), Vec.QMat(), s => Con{Vec.mat_col0(M1), s}, Mat.mat_transpose(Nat.add(k, c2), Vec.mat_drop_col0(mat_hcat(M1, M2))), Vec.list_append(Vec.QVec(), Mat.mat_transpose(k, Vec.mat_drop_col0(M1)), Mat.mat_transpose(c2, M2)), ht))
def mat_col0_scale(+c1: Nat, +a: B.Q, +Bm: Vec.QMat(), hB: Vec.AllLen(1n+c1, Bm)) -> {Vec.mat_col0(mat_scale(a, Bm)) == Vec.qvec_scale(a, Vec.mat_col0(Bm)) : Vec.QVec()}:
  match Bm hB:
    case Nil{} _: {==}
    case Con{Nil{}, _} B.AndIntro{h0, _}: B.Empty.elim({Vec.mat_col0(mat_scale(a, Bm)) == Vec.qvec_scale(a, Vec.mat_col0(Bm)) : Vec.QVec()}, N.nat_zero_ne_succ(c1, h0))
    case Con{Con{+x, _}, +t} B.AndIntro{_, ht}: Equal.cong(Vec.QVec(), Vec.QVec(), s => Con{B.Q.mul(a, x), s}, Vec.mat_col0(mat_scale(a, t)), Vec.qvec_scale(a, Vec.mat_col0(t)), mat_col0_scale(c1, a, t, ht))
def mat_drop_col0_scale(+c1: Nat, +a: B.Q, +Bm: Vec.QMat(), hB: Vec.AllLen(1n+c1, Bm)) -> {Vec.mat_drop_col0(mat_scale(a, Bm)) == mat_scale(a, Vec.mat_drop_col0(Bm)) : Vec.QMat()}:
  match Bm hB:
    case Nil{} _: {==}
    case Con{Nil{}, _} B.AndIntro{h0, _}: B.Empty.elim({Vec.mat_drop_col0(mat_scale(a, Bm)) == mat_scale(a, Vec.mat_drop_col0(Bm)) : Vec.QMat()}, N.nat_zero_ne_succ(c1, h0))
    case Con{Con{_, +xs}, +t} B.AndIntro{_, ht}: Equal.cong(Vec.QMat(), Vec.QMat(), s => Con{Vec.qvec_scale(a, xs), s}, Vec.mat_drop_col0(mat_scale(a, t)), mat_scale(a, Vec.mat_drop_col0(t)), mat_drop_col0_scale(c1, a, t, ht))
def mat_col0_kron_col(+c1: Nat, +u: Vec.QVec(), +Bm: Vec.QMat(), +hB: Vec.AllLen(1n+c1, Bm)) -> {Vec.mat_col0(mat_kron_col(u, Bm)) == vec_kron(u, Vec.mat_col0(Bm)) : Vec.QVec()}:
  match u:
    case Nil{}: {==}
    case Con{+a, +us}: Equal.trans(Vec.QVec(), Vec.mat_col0(Vec.list_append(Vec.QVec(), mat_scale(a, Bm), mat_kron_col(us, Bm))), Vec.list_append(B.Q, Vec.mat_col0(mat_scale(a, Bm)), Vec.mat_col0(mat_kron_col(us, Bm))),
      Vec.list_append(B.Q, Vec.qvec_scale(a, Vec.mat_col0(Bm)), vec_kron(us, Vec.mat_col0(Bm))), Vec.mat_col0_append(mat_scale(a, Bm), mat_kron_col(us, Bm)),
      app_cong(B.Q, Vec.mat_col0(mat_scale(a, Bm)), Vec.qvec_scale(a, Vec.mat_col0(Bm)), Vec.mat_col0(mat_kron_col(us, Bm)), vec_kron(us, Vec.mat_col0(Bm)), mat_col0_scale(c1, a, Bm, hB), mat_col0_kron_col(c1, us, Bm, hB)))
def mat_drop_col0_kron_col(+c1: Nat, +u: Vec.QVec(), +Bm: Vec.QMat(), +hB: Vec.AllLen(1n+c1, Bm)) -> {Vec.mat_drop_col0(mat_kron_col(u, Bm)) == mat_kron_col(u, Vec.mat_drop_col0(Bm)) : Vec.QMat()}:
  match u:
    case Nil{}: {==}
    case Con{+a, +us}: Equal.trans(Vec.QMat(), Vec.mat_drop_col0(Vec.list_append(Vec.QVec(), mat_scale(a, Bm), mat_kron_col(us, Bm))), Vec.list_append(Vec.QVec(), Vec.mat_drop_col0(mat_scale(a, Bm)), Vec.mat_drop_col0(mat_kron_col(us, Bm))),
      Vec.list_append(Vec.QVec(), mat_scale(a, Vec.mat_drop_col0(Bm)), mat_kron_col(us, Vec.mat_drop_col0(Bm))), Vec.mat_drop_col0_append(mat_scale(a, Bm), mat_kron_col(us, Bm)),
      app_cong(Vec.QVec(), Vec.mat_drop_col0(mat_scale(a, Bm)), mat_scale(a, Vec.mat_drop_col0(Bm)), Vec.mat_drop_col0(mat_kron_col(us, Bm)), mat_kron_col(us, Vec.mat_drop_col0(Bm)), mat_drop_col0_scale(c1, a, Bm, hB), mat_drop_col0_kron_col(c1, us, Bm, hB)))
def mat_transpose_kron_col(+cB: Nat, +u: Vec.QVec(), +Bm: Vec.QMat(), hB: Vec.AllLen(cB, Bm)) -> {Mat.mat_transpose(cB, mat_kron_col(u, Bm)) == mat_kron_row(u, Mat.mat_transpose(cB, Bm)) : Vec.QMat()}:
  match cB hB:
    case 0n _: {==}
    case 1n+k +hk:
      +ht = Equal.trans(Vec.QMat(), Mat.mat_transpose(k, Vec.mat_drop_col0(mat_kron_col(u, Bm))), Mat.mat_transpose(k, mat_kron_col(u, Vec.mat_drop_col0(Bm))), mat_kron_row(u, Mat.mat_transpose(k, Vec.mat_drop_col0(Bm))),
        Equal.cong(Vec.QMat(), Vec.QMat(), s => Mat.mat_transpose(k, s), Vec.mat_drop_col0(mat_kron_col(u, Bm)), mat_kron_col(u, Vec.mat_drop_col0(Bm)), mat_drop_col0_kron_col(k, u, Bm, hk)),
        mat_transpose_kron_col(k, u, Vec.mat_drop_col0(Bm), Vec.mat_drop_col0_all_len(k, Bm, hk)))
      Equal.trans(Vec.QMat(), Con{Vec.mat_col0(mat_kron_col(u, Bm)), Mat.mat_transpose(k, Vec.mat_drop_col0(mat_kron_col(u, Bm)))}, Con{vec_kron(u, Vec.mat_col0(Bm)), Mat.mat_transpose(k, Vec.mat_drop_col0(mat_kron_col(u, Bm)))},
        Con{vec_kron(u, Vec.mat_col0(Bm)), mat_kron_row(u, Mat.mat_transpose(k, Vec.mat_drop_col0(Bm)))},
        Equal.cong(Vec.QVec(), Vec.QMat(), s => Con{s, Mat.mat_transpose(k, Vec.mat_drop_col0(mat_kron_col(u, Bm)))}, Vec.mat_col0(mat_kron_col(u, Bm)), vec_kron(u, Vec.mat_col0(Bm)), mat_col0_kron_col(k, u, Bm, hk)),
        Equal.cong(Vec.QMat(), Vec.QMat(), s => Con{vec_kron(u, Vec.mat_col0(Bm)), s}, Mat.mat_transpose(k, Vec.mat_drop_col0(mat_kron_col(u, Bm))), mat_kron_row(u, Mat.mat_transpose(k, Vec.mat_drop_col0(Bm))), ht))
def mat_hcat_append(+X1: Vec.QMat(), +X2: Vec.QMat(), +Y1: Vec.QMat(), +Y2: Vec.QMat(), hl: {Vec.list_len(Vec.QVec(), X1) == Vec.list_len(Vec.QVec(), Y1) : Nat}) ->
  {mat_hcat(Vec.list_append(Vec.QVec(), X1, X2), Vec.list_append(Vec.QVec(), Y1, Y2)) == Vec.list_append(Vec.QVec(), mat_hcat(X1, Y1), mat_hcat(X2, Y2)) : Vec.QMat()}:
  match X1 Y1 hl:
    case Nil{} Nil{} _: {==}
    case Nil{} Con{_, t2} e: B.Empty.elim({mat_hcat(X2, Vec.list_append(Vec.QVec(), Y1, Y2)) == mat_hcat(X2, Y2) : Vec.QMat()}, N.nat_zero_ne_succ(Vec.list_len(Vec.QVec(), t2), e))
    case Con{_, t1} Nil{} e: B.Empty.elim({mat_hcat(Vec.list_append(Vec.QVec(), X1, X2), Y2) == mat_hcat(X2, Y2) : Vec.QMat()}, N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t1), e))
    case Con{+r1, +t1} Con{+r2, +t2} e: Equal.cong(Vec.QMat(), Vec.QMat(), s => Con{Vec.list_append(B.Q, r1, r2), s}, mat_hcat(Vec.list_append(Vec.QVec(), t1, X2), Vec.list_append(Vec.QVec(), t2, Y2)), Vec.list_append(Vec.QVec(), mat_hcat(t1, t2), mat_hcat(X2, Y2)), mat_hcat_append(t1, X2, t2, Y2, N.nat_succ_inj(Vec.list_len(Vec.QVec(), t1), Vec.list_len(Vec.QVec(), t2), e)))
def mat_scale_len(+a: B.Q, +Bm: Vec.QMat()) -> {Vec.list_len(Vec.QVec(), mat_scale(a, Bm)) == Vec.list_len(Vec.QVec(), Bm) : Nat}:
  match Bm:
    case Nil{}: {==}
    case Con{_, +t}: Equal.cong(Nat, Nat, s => 1n+s, Vec.list_len(Vec.QVec(), mat_scale(a, t)), Vec.list_len(Vec.QVec(), t), mat_scale_len(a, t))
def mat_kron_row_len(+rowA: Vec.QVec(), +Bm: Vec.QMat()) -> {Vec.list_len(Vec.QVec(), mat_kron_row(rowA, Bm)) == Vec.list_len(Vec.QVec(), Bm) : Nat}:
  match Bm:
    case Nil{}: {==}
    case Con{_, +t}: Equal.cong(Nat, Nat, s => 1n+s, Vec.list_len(Vec.QVec(), mat_kron_row(rowA, t)), Vec.list_len(Vec.QVec(), t), mat_kron_row_len(rowA, t))
def mat_hcat_scale_kron_row(+a: B.Q, +as: Vec.QVec(), +Bm: Vec.QMat()) -> {mat_hcat(mat_scale(a, Bm), mat_kron_row(as, Bm)) == mat_kron_row(Con{a, as}, Bm) : Vec.QMat()}:
  match Bm:
    case Nil{}: {==}
    case Con{+r, +t}: Equal.cong(Vec.QMat(), Vec.QMat(), s => Con{vec_kron(Con{a, as}, r), s}, mat_hcat(mat_scale(a, t), mat_kron_row(as, t)), mat_kron_row(Con{a, as}, t), mat_hcat_scale_kron_row(a, as, t))
def mat_kron_split_col0(+cA1: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), hA: Vec.AllLen(1n+cA1, A)) -> {mat_kron(A, Bm) == mat_hcat(mat_kron_col(Vec.mat_col0(A), Bm), mat_kron(Vec.mat_drop_col0(A), Bm)) : Vec.QMat()}:
  match A hA:
    case Nil{} _: {==}
    case Con{Nil{}, _} B.AndIntro{h0, _}: B.Empty.elim({mat_kron(A, Bm) == mat_hcat(mat_kron_col(Vec.mat_col0(A), Bm), mat_kron(Vec.mat_drop_col0(A), Bm)) : Vec.QMat()}, N.nat_zero_ne_succ(cA1, h0))
    case Con{Con{+a, +as}, +rest} B.AndIntro{_, hrest}:
      +hl = Equal.trans(Nat, Vec.list_len(Vec.QVec(), mat_scale(a, Bm)), Vec.list_len(Vec.QVec(), Bm), Vec.list_len(Vec.QVec(), mat_kron_row(as, Bm)), mat_scale_len(a, Bm), Equal.sym(Nat, Vec.list_len(Vec.QVec(), mat_kron_row(as, Bm)), Vec.list_len(Vec.QVec(), Bm), mat_kron_row_len(as, Bm)))
      Equal.trans(Vec.QMat(), Vec.list_append(Vec.QVec(), mat_kron_row(Con{a, as}, Bm), mat_kron(rest, Bm)),
        Vec.list_append(Vec.QVec(), mat_hcat(mat_scale(a, Bm), mat_kron_row(as, Bm)), mat_hcat(mat_kron_col(Vec.mat_col0(rest), Bm), mat_kron(Vec.mat_drop_col0(rest), Bm))),
        mat_hcat(Vec.list_append(Vec.QVec(), mat_scale(a, Bm), mat_kron_col(Vec.mat_col0(rest), Bm)), Vec.list_append(Vec.QVec(), mat_kron_row(as, Bm), mat_kron(Vec.mat_drop_col0(rest), Bm))),
        app_cong(Vec.QVec(), mat_kron_row(Con{a, as}, Bm), mat_hcat(mat_scale(a, Bm), mat_kron_row(as, Bm)), mat_kron(rest, Bm), mat_hcat(mat_kron_col(Vec.mat_col0(rest), Bm), mat_kron(Vec.mat_drop_col0(rest), Bm)),
          Equal.sym(Vec.QMat(), mat_hcat(mat_scale(a, Bm), mat_kron_row(as, Bm)), mat_kron_row(Con{a, as}, Bm), mat_hcat_scale_kron_row(a, as, Bm)), mat_kron_split_col0(cA1, rest, Bm, hrest)),
        Equal.sym(Vec.QMat(), mat_hcat(Vec.list_append(Vec.QVec(), mat_scale(a, Bm), mat_kron_col(Vec.mat_col0(rest), Bm)), Vec.list_append(Vec.QVec(), mat_kron_row(as, Bm), mat_kron(Vec.mat_drop_col0(rest), Bm))),
          Vec.list_append(Vec.QVec(), mat_hcat(mat_scale(a, Bm), mat_kron_row(as, Bm)), mat_hcat(mat_kron_col(Vec.mat_col0(rest), Bm), mat_kron(Vec.mat_drop_col0(rest), Bm))), mat_hcat_append(mat_scale(a, Bm), mat_kron_col(Vec.mat_col0(rest), Bm), mat_kron_row(as, Bm), mat_kron(Vec.mat_drop_col0(rest), Bm), hl)))
def mat_scale_all_len(+cB: Nat, +a: B.Q, +Bm: Vec.QMat(), hB: Vec.AllLen(cB, Bm)) -> Vec.AllLen(cB, mat_scale(a, Bm)):
  match Bm hB:
    case Nil{} _: Unit{}
    case Con{+r, +t} B.AndIntro{hr, ht}: B.AndIntro{Equal.trans(Nat, RM.vec_len(Vec.qvec_scale(a, r)), RM.vec_len(r), cB, Vec.qvec_scale_len(a, r), hr), mat_scale_all_len(cB, a, t, ht)}
def mat_kron_col_all_len(+cB: Nat, +u: Vec.QVec(), +Bm: Vec.QMat(), +hB: Vec.AllLen(cB, Bm)) -> Vec.AllLen(cB, mat_kron_col(u, Bm)):
  match u:
    case Nil{}: Unit{}
    case Con{+a, +us}: Vec.all_len_append(cB, mat_scale(a, Bm), mat_kron_col(us, Bm), mat_scale_all_len(cB, a, Bm, hB), mat_kron_col_all_len(cB, us, Bm, hB))
def mat_kron_col_len(+u: Vec.QVec(), +Bm: Vec.QMat()) -> {Vec.list_len(Vec.QVec(), mat_kron_col(u, Bm)) == N.nat_mul(RM.vec_len(u), Vec.list_len(Vec.QVec(), Bm)) : Nat}:
  match u:
    case Nil{}: {==}
    case Con{+a, +us}: Equal.trans(Nat, Vec.list_len(Vec.QVec(), Vec.list_append(Vec.QVec(), mat_scale(a, Bm), mat_kron_col(us, Bm))), Nat.add(Vec.list_len(Vec.QVec(), mat_scale(a, Bm)), Vec.list_len(Vec.QVec(), mat_kron_col(us, Bm))),
      Nat.add(Vec.list_len(Vec.QVec(), Bm), N.nat_mul(RM.vec_len(us), Vec.list_len(Vec.QVec(), Bm))), Vec.list_len_append(Vec.QVec(), mat_scale(a, Bm), mat_kron_col(us, Bm)),
      N.nat_add_cong(Vec.list_len(Vec.QVec(), mat_scale(a, Bm)), Vec.list_len(Vec.QVec(), Bm), Vec.list_len(Vec.QVec(), mat_kron_col(us, Bm)), N.nat_mul(RM.vec_len(us), Vec.list_len(Vec.QVec(), Bm)), mat_scale_len(a, Bm), mat_kron_col_len(us, Bm)))
def mat_kron_rows_len(+A: Vec.QMat(), +Bm: Vec.QMat()) -> {Vec.list_len(Vec.QVec(), mat_kron(A, Bm)) == N.nat_mul(Vec.list_len(Vec.QVec(), A), Vec.list_len(Vec.QVec(), Bm)) : Nat}:
  match A:
    case Nil{}: {==}
    case Con{+r, +t}: Equal.trans(Nat, Vec.list_len(Vec.QVec(), Vec.list_append(Vec.QVec(), mat_kron_row(r, Bm), mat_kron(t, Bm))), Nat.add(Vec.list_len(Vec.QVec(), mat_kron_row(r, Bm)), Vec.list_len(Vec.QVec(), mat_kron(t, Bm))),
      Nat.add(Vec.list_len(Vec.QVec(), Bm), N.nat_mul(Vec.list_len(Vec.QVec(), t), Vec.list_len(Vec.QVec(), Bm))), Vec.list_len_append(Vec.QVec(), mat_kron_row(r, Bm), mat_kron(t, Bm)),
      N.nat_add_cong(Vec.list_len(Vec.QVec(), mat_kron_row(r, Bm)), Vec.list_len(Vec.QVec(), Bm), Vec.list_len(Vec.QVec(), mat_kron(t, Bm)), N.nat_mul(Vec.list_len(Vec.QVec(), t), Vec.list_len(Vec.QVec(), Bm)), mat_kron_row_len(r, Bm), mat_kron_rows_len(t, Bm)))
def mat_kron_transpose(+cA: Nat, +cB: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), hA: Vec.AllLen(cA, A), +hB: Vec.AllLen(cB, Bm)) ->
  {Mat.mat_transpose(N.nat_mul(cA, cB), mat_kron(A, Bm)) == mat_kron(Mat.mat_transpose(cA, A), Mat.mat_transpose(cB, Bm)) : Vec.QMat()}:
  match cA hA:
    case 0n _: {==}
    case 1n+k +hk:
      +M1 = mat_kron_col(Vec.mat_col0(A), Bm); +M2 = mat_kron(Vec.mat_drop_col0(A), Bm); +rB = Vec.list_len(Vec.QVec(), Bm)
      +hln = N.nat_eq_t3(Vec.list_len(Vec.QVec(), M1), N.nat_mul(RM.vec_len(Vec.mat_col0(A)), rB), N.nat_mul(Vec.list_len(Vec.QVec(), Vec.mat_drop_col0(A)), rB), Vec.list_len(Vec.QVec(), M2), mat_kron_col_len(Vec.mat_col0(A), Bm),
        Equal.cong(Nat, Nat, s => N.nat_mul(s, rB), RM.vec_len(Vec.mat_col0(A)), Vec.list_len(Vec.QVec(), Vec.mat_drop_col0(A)), Equal.trans(Nat, RM.vec_len(Vec.mat_col0(A)), Vec.list_len(Vec.QVec(), A), Vec.list_len(Vec.QVec(), Vec.mat_drop_col0(A)), Vec.mat_col0_len(A), Equal.sym(Nat, Vec.list_len(Vec.QVec(), Vec.mat_drop_col0(A)), Vec.list_len(Vec.QVec(), A), Vec.mat_drop_col0_len(A)))),
        Equal.sym(Nat, Vec.list_len(Vec.QVec(), M2), N.nat_mul(Vec.list_len(Vec.QVec(), Vec.mat_drop_col0(A)), rB), mat_kron_rows_len(Vec.mat_drop_col0(A), Bm)))
      Equal.trans(Vec.QMat(), Mat.mat_transpose(Nat.add(cB, N.nat_mul(k, cB)), mat_kron(A, Bm)), Vec.list_append(Vec.QVec(), Mat.mat_transpose(cB, M1), Mat.mat_transpose(N.nat_mul(k, cB), M2)),
        Vec.list_append(Vec.QVec(), mat_kron_row(Vec.mat_col0(A), Mat.mat_transpose(cB, Bm)), mat_kron(Mat.mat_transpose(k, Vec.mat_drop_col0(A)), Mat.mat_transpose(cB, Bm))),
        Equal.trans(Vec.QMat(), Mat.mat_transpose(Nat.add(cB, N.nat_mul(k, cB)), mat_kron(A, Bm)), Mat.mat_transpose(Nat.add(cB, N.nat_mul(k, cB)), mat_hcat(M1, M2)), Vec.list_append(Vec.QVec(), Mat.mat_transpose(cB, M1), Mat.mat_transpose(N.nat_mul(k, cB), M2)),
          Equal.cong(Vec.QMat(), Vec.QMat(), s => Mat.mat_transpose(Nat.add(cB, N.nat_mul(k, cB)), s), mat_kron(A, Bm), mat_hcat(M1, M2), mat_kron_split_col0(k, A, Bm, hk)), mat_transpose_hcat(cB, N.nat_mul(k, cB), M1, M2, hln, mat_kron_col_all_len(cB, Vec.mat_col0(A), Bm, hB))),
        app_cong(Vec.QVec(), Mat.mat_transpose(cB, M1), mat_kron_row(Vec.mat_col0(A), Mat.mat_transpose(cB, Bm)), Mat.mat_transpose(N.nat_mul(k, cB), M2), mat_kron(Mat.mat_transpose(k, Vec.mat_drop_col0(A)), Mat.mat_transpose(cB, Bm)),
          mat_transpose_kron_col(cB, Vec.mat_col0(A), Bm, hB), mat_kron_transpose(k, cB, Vec.mat_drop_col0(A), Bm, Vec.mat_drop_col0_all_len(k, A, hk), hB)))

def mat_mul_row_append(+row: Vec.QVec(), +X: Vec.QMat(), +Y: Vec.QMat()) -> {Mat.mat_mul_row(row, Vec.list_append(Vec.QVec(), X, Y)) == Vec.list_append(B.Q, Mat.mat_mul_row(row, X), Mat.mat_mul_row(row, Y)) : Vec.QVec()}:
  match X:
    case Nil{}: {==}
    case Con{+c, +t}: Equal.cong(Vec.QVec(), Vec.QVec(), s => Con{Vec.qdot(row, c), s}, Mat.mat_mul_row(row, Vec.list_append(Vec.QVec(), t, Y)), Vec.list_append(B.Q, Mat.mat_mul_row(row, t), Mat.mat_mul_row(row, Y)), mat_mul_row_append(row, t, Y))
def mat_mul_t_append(+A1: Vec.QMat(), +A2: Vec.QMat(), +Bt: Vec.QMat()) -> {Mat.mat_mul_t(Vec.list_append(Vec.QVec(), A1, A2), Bt) == Vec.list_append(Vec.QVec(), Mat.mat_mul_t(A1, Bt), Mat.mat_mul_t(A2, Bt)) : Vec.QMat()}:
  match A1:
    case Nil{}: {==}
    case Con{+r, +t}: Equal.cong(Vec.QMat(), Vec.QMat(), s => Con{Mat.mat_mul_row(r, Bt), s}, Mat.mat_mul_t(Vec.list_append(Vec.QVec(), t, A2), Bt), Vec.list_append(Vec.QVec(), Mat.mat_mul_t(t, Bt), Mat.mat_mul_t(A2, Bt)), mat_mul_t_append(t, A2, Bt))
def mat_mul_row_kron_row(+kA: Nat, +kB: Nat, +rowA: Vec.QVec(), +rowB: Vec.QVec(), +colC: Vec.QVec(), +Dt: Vec.QMat(), +hrA: {RM.vec_len(rowA) == kA : Nat}, +hrB: {RM.vec_len(rowB) == kB : Nat}, +hcC: {RM.vec_len(colC) == kA : Nat}, hDt: Vec.AllLen(kB, Dt)) ->
  Vec.qvec_eq(Mat.mat_mul_row(vec_kron(rowA, rowB), mat_kron_row(colC, Dt)), Vec.qvec_scale(Vec.qdot(rowA, colC), Mat.mat_mul_row(rowB, Dt))):
  match Dt hDt:
    case Nil{} _: Unit{}
    case Con{+colD, +restD} B.AndIntro{hcD, hrestD}: B.AndIntro{qdot_vec_kron(rowA, colC, rowB, colD, Equal.trans(Nat, RM.vec_len(rowA), kA, RM.vec_len(colC), hrA, Equal.sym(Nat, RM.vec_len(colC), kA, hcC)), Equal.trans(Nat, RM.vec_len(rowB), kB, RM.vec_len(colD), hrB, Equal.sym(Nat, RM.vec_len(colD), kB, hcD))), mat_mul_row_kron_row(kA, kB, rowA, rowB, colC, restD, hrA, hrB, hcC, hrestD)}
def mat_mul_row_kron(+kA: Nat, +kB: Nat, +rowA: Vec.QVec(), +rowB: Vec.QVec(), +Ct: Vec.QMat(), +Dt: Vec.QMat(), +hrA: {RM.vec_len(rowA) == kA : Nat}, +hrB: {RM.vec_len(rowB) == kB : Nat}, hCt: Vec.AllLen(kA, Ct), +hDt: Vec.AllLen(kB, Dt)) ->
  Vec.qvec_eq(Mat.mat_mul_row(vec_kron(rowA, rowB), mat_kron(Ct, Dt)), vec_kron(Mat.mat_mul_row(rowA, Ct), Mat.mat_mul_row(rowB, Dt))):
  match Ct hCt:
    case Nil{} _: Unit{}
    case Con{+colC, +restC} B.AndIntro{hcC, hrestC}:
      +v = vec_kron(rowA, rowB)
      Vec.qvec_eq_trans(Mat.mat_mul_row(v, Vec.list_append(Vec.QVec(), mat_kron_row(colC, Dt), mat_kron(restC, Dt))), Vec.list_append(B.Q, Mat.mat_mul_row(v, mat_kron_row(colC, Dt)), Mat.mat_mul_row(v, mat_kron(restC, Dt))), vec_kron(Mat.mat_mul_row(rowA, Con{colC, restC}), Mat.mat_mul_row(rowB, Dt)),
        Vec.qvec_eq_of_eq(Mat.mat_mul_row(v, Vec.list_append(Vec.QVec(), mat_kron_row(colC, Dt), mat_kron(restC, Dt))), Vec.list_append(B.Q, Mat.mat_mul_row(v, mat_kron_row(colC, Dt)), Mat.mat_mul_row(v, mat_kron(restC, Dt))), mat_mul_row_append(v, mat_kron_row(colC, Dt), mat_kron(restC, Dt))),
        qvec_eq_append(Mat.mat_mul_row(v, mat_kron_row(colC, Dt)), Vec.qvec_scale(Vec.qdot(rowA, colC), Mat.mat_mul_row(rowB, Dt)), Mat.mat_mul_row(v, mat_kron(restC, Dt)), vec_kron(Mat.mat_mul_row(rowA, restC), Mat.mat_mul_row(rowB, Dt)),
          mat_mul_row_kron_row(kA, kB, rowA, rowB, colC, Dt, hrA, hrB, hcC, hDt), mat_mul_row_kron(kA, kB, rowA, rowB, restC, Dt, hrA, hrB, hrestC, hDt)))
def mat_mul_t_kron_row(+kA: Nat, +kB: Nat, +rowA: Vec.QVec(), +Bm: Vec.QMat(), +Ct: Vec.QMat(), +Dt: Vec.QMat(), +hrA: {RM.vec_len(rowA) == kA : Nat}, hB: Vec.AllLen(kB, Bm), +hCt: Vec.AllLen(kA, Ct), +hDt: Vec.AllLen(kB, Dt)) ->
  Mat.mat_eq(Mat.mat_mul_t(mat_kron_row(rowA, Bm), mat_kron(Ct, Dt)), mat_kron_row(Mat.mat_mul_row(rowA, Ct), Mat.mat_mul_t(Bm, Dt))):
  match Bm hB:
    case Nil{} _: Unit{}
    case Con{+rowB, +restB} B.AndIntro{hrB, hrestB}: B.AndIntro{mat_mul_row_kron(kA, kB, rowA, rowB, Ct, Dt, hrA, hrB, hCt, hDt), mat_mul_t_kron_row(kA, kB, rowA, restB, Ct, Dt, hrA, hrestB, hCt, hDt)}
def mat_mul_t_kron(+kA: Nat, +kB: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), +Ct: Vec.QMat(), +Dt: Vec.QMat(), hA: Vec.AllLen(kA, A), +hB: Vec.AllLen(kB, Bm), +hCt: Vec.AllLen(kA, Ct), +hDt: Vec.AllLen(kB, Dt)) ->
  Mat.mat_eq(Mat.mat_mul_t(mat_kron(A, Bm), mat_kron(Ct, Dt)), mat_kron(Mat.mat_mul_t(A, Ct), Mat.mat_mul_t(Bm, Dt))):
  match A hA:
    case Nil{} _: Unit{}
    case Con{+rowA, +restA} B.AndIntro{hrA, hrestA}:
      +K = mat_kron(Ct, Dt)
      Mat.mat_eq_trans(Mat.mat_mul_t(Vec.list_append(Vec.QVec(), mat_kron_row(rowA, Bm), mat_kron(restA, Bm)), K), Vec.list_append(Vec.QVec(), Mat.mat_mul_t(mat_kron_row(rowA, Bm), K), Mat.mat_mul_t(mat_kron(restA, Bm), K)), mat_kron(Mat.mat_mul_t(Con{rowA, restA}, Ct), Mat.mat_mul_t(Bm, Dt)),
        Mat.mat_eq_of_eq(Mat.mat_mul_t(Vec.list_append(Vec.QVec(), mat_kron_row(rowA, Bm), mat_kron(restA, Bm)), K), Vec.list_append(Vec.QVec(), Mat.mat_mul_t(mat_kron_row(rowA, Bm), K), Mat.mat_mul_t(mat_kron(restA, Bm), K)), mat_mul_t_append(mat_kron_row(rowA, Bm), mat_kron(restA, Bm), K)),
        mat_eq_append(Mat.mat_mul_t(mat_kron_row(rowA, Bm), K), mat_kron_row(Mat.mat_mul_row(rowA, Ct), Mat.mat_mul_t(Bm, Dt)), Mat.mat_mul_t(mat_kron(restA, Bm), K), mat_kron(Mat.mat_mul_t(restA, Ct), Mat.mat_mul_t(Bm, Dt)),
          mat_mul_t_kron_row(kA, kB, rowA, Bm, Ct, Dt, hrA, hB, hCt, hDt), mat_mul_t_kron(kA, kB, restA, Bm, Ct, Dt, hrestA, hB, hCt, hDt)))
def mat_kron_mul(+rA: Nat, +kA: Nat, +cA: Nat, +rB: Nat, +kB: Nat, +cB: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), +C: Vec.QMat(), +D: Vec.QMat(), hA: Mat.mat_shape(rA, kA, A), hB: Mat.mat_shape(rB, kB, Bm), hC: Mat.mat_shape(kA, cA, C), hD: Mat.mat_shape(kB, cB, D)) ->
  Mat.mat_eq(Mat.mat_mul(N.nat_mul(cA, cB), mat_kron(A, Bm), mat_kron(C, D)), mat_kron(Mat.mat_mul(cA, A, C), Mat.mat_mul(cB, Bm, D))):
  match hA hB hC hD:
    case B.AndIntro{_, haA} B.AndIntro{_, haB} B.AndIntro{hrC, haC} B.AndIntro{hrD, haD}:
      B.Eq.subst(Vec.QMat(), t => Mat.mat_eq(Mat.mat_mul_t(mat_kron(A, Bm), t), mat_kron(Mat.mat_mul(cA, A, C), Mat.mat_mul(cB, Bm, D))),
        mat_kron(Mat.mat_transpose(cA, C), Mat.mat_transpose(cB, D)), Mat.mat_transpose(N.nat_mul(cA, cB), mat_kron(C, D)),
        Equal.sym(Vec.QMat(), Mat.mat_transpose(N.nat_mul(cA, cB), mat_kron(C, D)), mat_kron(Mat.mat_transpose(cA, C), Mat.mat_transpose(cB, D)), mat_kron_transpose(cA, cB, C, D, haC, haD)),
        mat_mul_t_kron(kA, kB, A, Bm, Mat.mat_transpose(cA, C), Mat.mat_transpose(cB, D), haA, haB, Mat.mat_transpose_all_len(cA, kA, C, hrC), Mat.mat_transpose_all_len(cB, kB, D, hrD)))

def mat_vec_kron_id_l_shift(+m1: Nat, +r: Nat, +c: Nat, +M: Vec.QMat(), +hM: Mat.mat_shape(r, c, M), +rem: Nat, +idx: Nat, +x0: Vec.QVec(), +xr: Vec.QVec(), +hx0: {RM.vec_len(x0) == c : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(mat_kron(Mat.mat_id.go(1n+m1, rem, 1n+idx), M), Vec.list_append(B.Q, x0, xr)), RM.mat_vec(mat_kron(Mat.mat_id.go(m1, rem, idx), M), xr)):
  match rem:
    case 0n: Unit{}
    case 1n+r1:
      +K1 = mat_kron_row(Mat.qvec_basis(1n+m1, 1n+idx), M); +K2 = mat_kron(Mat.mat_id.go(1n+m1, r1, 1n+(1n+idx)), M); +J1 = mat_kron_row(Mat.qvec_basis(m1, idx), M); +J2 = mat_kron(Mat.mat_id.go(m1, r1, 1n+idx), M); +x = Vec.list_append(B.Q, x0, xr)
      +hl1 = N.nat_eq_t3(RM.vec_len(Vec.qvec_scale(B.Q.zero(), RM.mat_vec(M, x0))), RM.vec_len(RM.mat_vec(M, x0)), r, RM.vec_len(RM.mat_vec(J1, xr)), Vec.qvec_scale_len(B.Q.zero(), RM.mat_vec(M, x0)), RM.mat_vec_len(r, c, M, x0, hM),
        Equal.sym(Nat, RM.vec_len(RM.mat_vec(J1, xr)), r, RM.mat_vec_len(r, N.nat_mul(m1, c), J1, xr, mat_kron_row_shape(m1, r, c, Mat.qvec_basis(m1, idx), M, Mat.qvec_basis_len(m1, idx), hM))))
      +hh = Vec.qvec_eq_trans(RM.mat_vec(K1, x), Vec.qvec_add(Vec.qvec_scale(B.Q.zero(), RM.mat_vec(M, x0)), RM.mat_vec(J1, xr)), RM.mat_vec(J1, xr),
        mat_vec_kron_row_cons(B.Q.zero(), Mat.qvec_basis(m1, idx), c, M, x0, xr, shape_all(r, c, M, hM), hx0), Vec.qvec_add_all_zero_l(Vec.qvec_scale(B.Q.zero(), RM.mat_vec(M, x0)), RM.mat_vec(J1, xr), hl1, Vec.qvec_scale_zero_all_zero(B.Q.zero(), RM.mat_vec(M, x0), B.Q.eq_refl(B.Q.zero()))))
      Vec.qvec_eq_t3(RM.mat_vec(Vec.list_append(Vec.QVec(), K1, K2), x), Vec.list_append(B.Q, RM.mat_vec(K1, x), RM.mat_vec(K2, x)), Vec.list_append(B.Q, RM.mat_vec(J1, xr), RM.mat_vec(J2, xr)), RM.mat_vec(Vec.list_append(Vec.QVec(), J1, J2), xr),
        Vec.qvec_eq_of_eq(RM.mat_vec(Vec.list_append(Vec.QVec(), K1, K2), x), Vec.list_append(B.Q, RM.mat_vec(K1, x), RM.mat_vec(K2, x)), mat_vec_append(K1, K2, x)),
        qvec_eq_append(RM.mat_vec(K1, x), RM.mat_vec(J1, xr), RM.mat_vec(K2, x), RM.mat_vec(J2, xr), hh, mat_vec_kron_id_l_shift(m1, r, c, M, hM, r1, 1n+idx, x0, xr, hx0)),
        Vec.qvec_eq_sym(RM.mat_vec(Vec.list_append(Vec.QVec(), J1, J2), xr), Vec.list_append(B.Q, RM.mat_vec(J1, xr), RM.mat_vec(J2, xr)), Vec.qvec_eq_of_eq(RM.mat_vec(Vec.list_append(Vec.QVec(), J1, J2), xr), Vec.list_append(B.Q, RM.mat_vec(J1, xr), RM.mat_vec(J2, xr)), mat_vec_append(J1, J2, xr))))
def mat_vec_diag_blocks(+n: Nat, +r: Nat, +c: Nat, +M: Vec.QMat(), +hM: Mat.mat_shape(r, c, M), +x: Vec.QVec(), hx: {RM.vec_len(x) == N.nat_mul(n, c) : Nat}) -> Vec.qvec_eq(RM.mat_vec(diag_blocks(n, M), x), vec_block_apply(n, c, M, x)):
  match n hx:
    case 0n _: Unit{}
    case 1n+n1 +hx1:
      +x0 = RM.vec_take(c, x); +xr = RM.vec_drop(c, x); +hx0 = RM.vec_take_len(c, N.nat_mul(n1, c), x, hx1); +hxr = RM.vec_drop_len(c, N.nat_mul(n1, c), x, hx1)
      +K1 = mat_kron_row(Mat.qvec_basis(1n+n1, 0n), M); +K2 = mat_kron(Mat.mat_id.go(1n+n1, n1, 1n), M); +xa = Vec.list_append(B.Q, x0, xr)
      +J0 = RM.mat_vec(mat_kron_row(Vec.qvec_zero(n1), M), xr); +v1 = Vec.qvec_scale(B.Q.one(), RM.mat_vec(M, x0))
      +hl1 = N.nat_eq_t3(RM.vec_len(v1), RM.vec_len(RM.mat_vec(M, x0)), r, RM.vec_len(J0), Vec.qvec_scale_len(B.Q.one(), RM.mat_vec(M, x0)), RM.mat_vec_len(r, c, M, x0, hM),
        Equal.sym(Nat, RM.vec_len(J0), r, RM.mat_vec_len(r, N.nat_mul(n1, c), mat_kron_row(Vec.qvec_zero(n1), M), xr, mat_kron_row_shape(n1, r, c, Vec.qvec_zero(n1), M, Vec.qvec_zero_len(n1), hM))))
      +hh = Vec.qvec_eq_t3(RM.mat_vec(K1, xa), Vec.qvec_add(v1, J0), Vec.qvec_add(J0, v1), RM.mat_vec(M, x0),
        mat_vec_kron_row_cons(B.Q.one(), Vec.qvec_zero(n1), c, M, x0, xr, shape_all(r, c, M, hM), hx0), Vec.qvec_add_comm(v1, J0),
        Vec.qvec_eq_trans(Vec.qvec_add(J0, v1), v1, RM.mat_vec(M, x0), Vec.qvec_add_all_zero_l(J0, v1, Equal.sym(Nat, RM.vec_len(v1), RM.vec_len(J0), hl1), mat_vec_kron_row_all_zero(Vec.qvec_zero(n1), M, xr, Vec.qvec_zero_all_zero(n1))), qvec_scale_one(RM.mat_vec(M, x0))))
      +ht = Vec.qvec_eq_trans(RM.mat_vec(K2, xa), RM.mat_vec(diag_blocks(n1, M), xr), vec_block_apply(n1, c, M, xr), mat_vec_kron_id_l_shift(n1, r, c, M, hM, n1, 0n, x0, xr, hx0), mat_vec_diag_blocks(n1, r, c, M, hM, xr, hxr))
      B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.mat_vec(diag_blocks(1n+n1, M), t), Vec.list_append(B.Q, RM.mat_vec(M, x0), vec_block_apply(n1, c, M, xr))), xa, x, RM.vec_take_drop_append(c, x),
        Vec.qvec_eq_trans(RM.mat_vec(Vec.list_append(Vec.QVec(), K1, K2), xa), Vec.list_append(B.Q, RM.mat_vec(K1, xa), RM.mat_vec(K2, xa)), Vec.list_append(B.Q, RM.mat_vec(M, x0), vec_block_apply(n1, c, M, xr)),
          Vec.qvec_eq_of_eq(RM.mat_vec(Vec.list_append(Vec.QVec(), K1, K2), xa), Vec.list_append(B.Q, RM.mat_vec(K1, xa), RM.mat_vec(K2, xa)), mat_vec_append(K1, K2, xa)), qvec_eq_append(RM.mat_vec(K1, xa), RM.mat_vec(M, x0), RM.mat_vec(K2, xa), vec_block_apply(n1, c, M, xr), hh, ht)))
def vec_block_apply_id(+m: Nat, +n: Nat, +x: Vec.QVec(), hx: {RM.vec_len(x) == N.nat_mul(m, n) : Nat}) -> Vec.qvec_eq(vec_block_apply(m, n, Mat.mat_id(n), x), x):
  match m hx:
    case 0n hx0:
      match x hx0:
        case Nil{} _: Unit{}
        case Con{_, xs} h0: B.Empty.elim(Vec.qvec_eq(Nil{}, x), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+m1 +hx1:
      Vec.qvec_eq_trans(Vec.list_append(B.Q, RM.mat_vec(Mat.mat_id(n), RM.vec_take(n, x)), vec_block_apply(m1, n, Mat.mat_id(n), RM.vec_drop(n, x))), Vec.list_append(B.Q, RM.vec_take(n, x), RM.vec_drop(n, x)), x,
        qvec_eq_append(RM.mat_vec(Mat.mat_id(n), RM.vec_take(n, x)), RM.vec_take(n, x), vec_block_apply(m1, n, Mat.mat_id(n), RM.vec_drop(n, x)), RM.vec_drop(n, x),
          RM.mat_vec_id(n, RM.vec_take(n, x), RM.vec_take_len(n, N.nat_mul(m1, n), x, hx1)), vec_block_apply_id(m1, n, RM.vec_drop(n, x), RM.vec_drop_len(n, N.nat_mul(m1, n), x, hx1))),
        Vec.qvec_eq_of_eq(Vec.list_append(B.Q, RM.vec_take(n, x), RM.vec_drop(n, x)), x, RM.vec_take_drop_append(n, x)))
def mat_kron_id(+m: Nat, +n: Nat) -> Mat.mat_eq(mat_kron(Mat.mat_id(m), Mat.mat_id(n)), Mat.mat_id(N.nat_mul(m, n))):
  mat_eq_of_mat_vec(~Vec.DPair<Nat, Nat>, ~(+p => N.nat_mul(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p))), ~(+p => N.nat_mul(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p))),
    ~(+p => mat_kron(Mat.mat_id(Vec.DPair.fst(Nat, Nat, p)), Mat.mat_id(Vec.DPair.snd(Nat, Nat, p)))), ~(+p => Mat.mat_id(N.nat_mul(Vec.DPair.fst(Nat, Nat, p), Vec.DPair.snd(Nat, Nat, p)))),
    ~(+p => +x => +hx =>
      +a = Vec.DPair.fst(Nat, Nat, p); +b = Vec.DPair.snd(Nat, Nat, p)
      Vec.qvec_eq_t3(RM.mat_vec(mat_kron(Mat.mat_id(a), Mat.mat_id(b)), x), vec_block_apply(a, b, Mat.mat_id(b), x), x, RM.mat_vec(Mat.mat_id(N.nat_mul(a, b)), x),
        mat_vec_diag_blocks(a, b, b, Mat.mat_id(b), Mat.mat_shape_id(b), x, hx), vec_block_apply_id(a, b, x, hx), Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_id(N.nat_mul(a, b)), x), x, RM.mat_vec_id(N.nat_mul(a, b), x, hx)))),
    Vec.MkDPair{m, n}, mat_kron_shape(m, m, n, n, Mat.mat_id(m), Mat.mat_id(n), Mat.mat_shape_id(m), Mat.mat_shape_id(n)), Mat.mat_shape_id(N.nat_mul(m, n)))
def mat_kron_sym(+m: Nat, +n: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), hA: Mat.mat_shape(m, m, A), hB: Mat.mat_shape(n, n, Bm), hAs: Mat.mat_eq(Mat.mat_transpose(m, A), A), hBs: Mat.mat_eq(Mat.mat_transpose(n, Bm), Bm)) ->
  Mat.mat_eq(Mat.mat_transpose(N.nat_mul(m, n), mat_kron(A, Bm)), mat_kron(A, Bm)):
  B.Eq.subst(Vec.QMat(), t => Mat.mat_eq(t, mat_kron(A, Bm)), mat_kron(Mat.mat_transpose(m, A), Mat.mat_transpose(n, Bm)), Mat.mat_transpose(N.nat_mul(m, n), mat_kron(A, Bm)),
    Equal.sym(Vec.QMat(), Mat.mat_transpose(N.nat_mul(m, n), mat_kron(A, Bm)), mat_kron(Mat.mat_transpose(m, A), Mat.mat_transpose(n, Bm)), mat_kron_transpose(m, n, A, Bm, shape_all(m, m, A, hA), shape_all(n, n, Bm, hB))),
    mat_kron_congr(Mat.mat_transpose(m, A), A, Mat.mat_transpose(n, Bm), Bm, hAs, hBs))
def mat_kron_inv(+m: Nat, +n: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), +hA: Mat.mat_shape(m, m, A), +hB: Mat.mat_shape(n, n, Bm), hAi: Mat.mat_eq(Mat.mat_mul(m, A, A), Mat.mat_id(m)), hBi: Mat.mat_eq(Mat.mat_mul(n, Bm, Bm), Mat.mat_id(n))) ->
  Mat.mat_eq(Mat.mat_mul(N.nat_mul(m, n), mat_kron(A, Bm), mat_kron(A, Bm)), Mat.mat_id(N.nat_mul(m, n))):
  Mat.mat_eq_trans(Mat.mat_mul(N.nat_mul(m, n), mat_kron(A, Bm), mat_kron(A, Bm)), mat_kron(Mat.mat_mul(m, A, A), Mat.mat_mul(n, Bm, Bm)), Mat.mat_id(N.nat_mul(m, n)),
    mat_kron_mul(m, m, m, n, n, n, A, Bm, A, Bm, hA, hB, hA, hB),
    Mat.mat_eq_trans(mat_kron(Mat.mat_mul(m, A, A), Mat.mat_mul(n, Bm, Bm)), mat_kron(Mat.mat_id(m), Mat.mat_id(n)), Mat.mat_id(N.nat_mul(m, n)),
      mat_kron_congr(Mat.mat_mul(m, A, A), Mat.mat_id(m), Mat.mat_mul(n, Bm, Bm), Mat.mat_id(n), hAi, hBi), mat_kron_id(m, n)))
def mat_kron_ones(+m: Nat, +n: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), +hA: Mat.mat_shape(m, m, A), +hB: Mat.mat_shape(n, n, Bm), hA1: Vec.qvec_eq(RM.mat_vec(A, RM.vec_ones(m)), RM.vec_ones(m)), hB1: Vec.qvec_eq(RM.mat_vec(Bm, RM.vec_ones(n)), RM.vec_ones(n))) ->
  Vec.qvec_eq(RM.mat_vec(mat_kron(A, Bm), RM.vec_ones(N.nat_mul(m, n))), RM.vec_ones(N.nat_mul(m, n))):
  +om = RM.vec_ones(m); +on = RM.vec_ones(n); +omn = RM.vec_ones(N.nat_mul(m, n)); +hk = Vec.qvec_eq_trans(vec_kron(om, on), RM.vec_lift(n, om), omn, vec_kron_ones_r(om, n), Vec.qvec_eq_of_eq(RM.vec_lift(n, om), omn, RM.vec_lift_ones(m, n)))
  Vec.qvec_eq_t3(RM.mat_vec(mat_kron(A, Bm), omn), RM.mat_vec(mat_kron(A, Bm), vec_kron(om, on)), vec_kron(RM.mat_vec(A, om), RM.mat_vec(Bm, on)), omn,
    RM.mat_vec_congr(mat_kron(A, Bm), mat_kron(A, Bm), omn, vec_kron(om, on), Mat.mat_eq_refl(mat_kron(A, Bm)), Vec.qvec_eq_sym(vec_kron(om, on), omn, hk)),
    mat_vec_kron(m, n, A, Bm, om, on, shape_all(m, m, A, hA), shape_all(n, n, Bm, hB), RM.vec_ones_len(m), RM.vec_ones_len(n)),
    Vec.qvec_eq_trans(vec_kron(RM.mat_vec(A, om), RM.mat_vec(Bm, on)), vec_kron(om, on), omn, vec_kron_congr(RM.mat_vec(A, om), om, RM.mat_vec(Bm, on), on, hA1, hB1), hk))
def diag_blocks_lift_fix(+n: Nat, +m: Nat, +M: Vec.QMat(), +hM: Mat.mat_shape(m, m, M), h1: Vec.qvec_eq(RM.mat_vec(M, RM.vec_ones(m)), RM.vec_ones(m)), +g: Vec.QVec(), +hg: {RM.vec_len(g) == n : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(diag_blocks(n, M), RM.vec_lift(m, g)), RM.vec_lift(m, g)):
  +D = diag_blocks(n, M); +om = RM.vec_ones(m)
  Vec.qvec_eq_t3(RM.mat_vec(D, RM.vec_lift(m, g)), RM.mat_vec(D, vec_kron(g, om)), vec_kron(RM.mat_vec(Mat.mat_id(n), g), RM.mat_vec(M, om)), RM.vec_lift(m, g),
    RM.mat_vec_congr(D, D, RM.vec_lift(m, g), vec_kron(g, om), Mat.mat_eq_refl(D), Vec.qvec_eq_sym(vec_kron(g, om), RM.vec_lift(m, g), vec_kron_ones_r(g, m))),
    mat_vec_kron(n, m, Mat.mat_id(n), M, g, om, shape_all(n, n, Mat.mat_id(n), Mat.mat_shape_id(n)), shape_all(m, m, M, hM), hg, RM.vec_ones_len(m)),
    Vec.qvec_eq_trans(vec_kron(RM.mat_vec(Mat.mat_id(n), g), RM.mat_vec(M, om)), vec_kron(g, om), RM.vec_lift(m, g), vec_kron_congr(RM.mat_vec(Mat.mat_id(n), g), g, RM.mat_vec(M, om), om, RM.mat_vec_id(n, g, hg), h1), vec_kron_ones_r(g, m)))
def mat_vec_kron_id_r_lift(+m: Nat, +d: Nat, +A: Vec.QMat(), +hA: Mat.mat_shape(m, m, A), +u: Vec.QVec(), +hu: {RM.vec_len(u) == m : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(mat_kron(A, Mat.mat_id(d)), RM.vec_lift(d, u)), RM.vec_lift(d, RM.mat_vec(A, u))):
  +K = mat_kron(A, Mat.mat_id(d)); +od = RM.vec_ones(d)
  Vec.qvec_eq_t3(RM.mat_vec(K, RM.vec_lift(d, u)), RM.mat_vec(K, vec_kron(u, od)), vec_kron(RM.mat_vec(A, u), RM.mat_vec(Mat.mat_id(d), od)), RM.vec_lift(d, RM.mat_vec(A, u)),
    RM.mat_vec_congr(K, K, RM.vec_lift(d, u), vec_kron(u, od), Mat.mat_eq_refl(K), Vec.qvec_eq_sym(vec_kron(u, od), RM.vec_lift(d, u), vec_kron_ones_r(u, d))),
    mat_vec_kron(m, d, A, Mat.mat_id(d), u, od, shape_all(m, m, A, hA), shape_all(d, d, Mat.mat_id(d), Mat.mat_shape_id(d)), hu, RM.vec_ones_len(d)),
    Vec.qvec_eq_trans(vec_kron(RM.mat_vec(A, u), RM.mat_vec(Mat.mat_id(d), od)), vec_kron(RM.mat_vec(A, u), od), RM.vec_lift(d, RM.mat_vec(A, u)), vec_kron_congr(RM.mat_vec(A, u), RM.mat_vec(A, u), RM.mat_vec(Mat.mat_id(d), od), od, Vec.qvec_eq_refl(RM.mat_vec(A, u)), RM.mat_vec_id(d, od, RM.vec_ones_len(d))), vec_kron_ones_r(RM.mat_vec(A, u), d)))

# --- 2. Swap Involution (`mat_swap(d)`) via `diag_blocks(r, [e_a])` ---

def basis_row(+c: Nat, +a: Nat) -> Vec.QMat(): Con{Mat.qvec_basis(c, a), Nil{}}
def basis_row_shape(+c: Nat, +a: Nat) -> Mat.mat_shape(1n, c, basis_row(c, a)): B.AndIntro{{==}, B.AndIntro{Mat.qvec_basis_len(c, a), Unit{}}}
def mat_swap_rect(+r: Nat, +c: Nat, +rem: Nat, +a: Nat) -> Vec.QMat():
  match rem:
    case 0n: Nil{}
    case 1n+r1: Vec.list_append(Vec.QVec(), diag_blocks(r, basis_row(c, a)), mat_swap_rect(r, c, r1, 1n+a))
def mat_swap(+d: Nat) -> Vec.QMat(): mat_swap_rect(d, d, d, 0n)

def mat_swap_rect_shape(+r: Nat, +c: Nat, +rem: Nat, +a: Nat) -> Mat.mat_shape(N.nat_mul(rem, r), N.nat_mul(r, c), mat_swap_rect(r, c, rem, a)):
  match rem:
    case 0n: B.AndIntro{{==}, Unit{}}
    case 1n+r1:
      +S1 = diag_blocks(r, basis_row(c, a)); +S2 = mat_swap_rect(r, c, r1, 1n+a); +rc = N.nat_mul(r, c)
      +h1 = B.Eq.subst(Nat, t => Mat.mat_shape(t, rc, S1), N.nat_mul(r, 1n), r, N.nat_mul_one_r(r), mat_kron_shape(r, r, 1n, c, Mat.mat_id(r), basis_row(c, a), Mat.mat_shape_id(r), basis_row_shape(c, a)))
      +h2 = mat_swap_rect_shape(r, c, r1, 1n+a)
      B.AndIntro{Equal.trans(Nat, Vec.list_len(Vec.QVec(), Vec.list_append(Vec.QVec(), S1, S2)), Nat.add(Vec.list_len(Vec.QVec(), S1), Vec.list_len(Vec.QVec(), S2)), Nat.add(r, N.nat_mul(r1, r)),
        Vec.list_len_append(Vec.QVec(), S1, S2), N.nat_add_cong(Vec.list_len(Vec.QVec(), S1), r, Vec.list_len(Vec.QVec(), S2), N.nat_mul(r1, r), shape_rows(r, rc, S1, h1), shape_rows(N.nat_mul(r1, r), rc, S2, h2))),
        Vec.all_len_append(rc, S1, S2, shape_all(r, rc, S1, h1), shape_all(N.nat_mul(r1, r), rc, S2, h2))}
def mat_swap_shape(+d: Nat) -> Mat.mat_shape(N.nat_mul(d, d), N.nat_mul(d, d), mat_swap(d)): mat_swap_rect_shape(d, d, d, 0n)

def vec_unflatten(+r: Nat, +c: Nat, +z: Vec.QVec()) -> Vec.QMat():
  match r:
    case 0n: Nil{}
    case 1n+r1: Con{RM.vec_take(c, z), vec_unflatten(r1, c, RM.vec_drop(c, z))}
def vec_unflatten_shape(+r: Nat, +c: Nat, +z: Vec.QVec(), hz: {RM.vec_len(z) == N.nat_mul(r, c) : Nat}) -> Mat.mat_shape(r, c, vec_unflatten(r, c, z)):
  match r hz:
    case 0n _: B.AndIntro{{==}, Unit{}}
    case 1n+r1 +hz1:
      +U = vec_unflatten(r1, c, RM.vec_drop(c, z)); +ih = vec_unflatten_shape(r1, c, RM.vec_drop(c, z), RM.vec_drop_len(c, N.nat_mul(r1, c), z, hz1))
      B.AndIntro{Equal.cong(Nat, Nat, s => 1n+s, Vec.list_len(Vec.QVec(), U), r1, shape_rows(r1, c, U, ih)), B.AndIntro{RM.vec_take_len(c, N.nat_mul(r1, c), z, hz1), shape_all(r1, c, U, ih)}}
def mat_flatten_unflatten(+r: Nat, +c: Nat, +z: Vec.QVec(), hz: {RM.vec_len(z) == N.nat_mul(r, c) : Nat}) -> {Mat.mat_flatten(vec_unflatten(r, c, z)) == z : Vec.QVec()}:
  match r hz:
    case 0n hz0:
      match z hz0:
        case Nil{} _: {==}
        case Con{_, xs} h0: B.Empty.elim({Nil{} == z : Vec.QVec()}, N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+r1 +hz1: Equal.trans(Vec.QVec(), Vec.list_append(B.Q, RM.vec_take(c, z), Mat.mat_flatten(vec_unflatten(r1, c, RM.vec_drop(c, z)))), Vec.list_append(B.Q, RM.vec_take(c, z), RM.vec_drop(c, z)), z,
      Equal.cong(Vec.QVec(), Vec.QVec(), s => Vec.list_append(B.Q, RM.vec_take(c, z), s), Mat.mat_flatten(vec_unflatten(r1, c, RM.vec_drop(c, z))), RM.vec_drop(c, z), mat_flatten_unflatten(r1, c, RM.vec_drop(c, z), RM.vec_drop_len(c, N.nat_mul(r1, c), z, hz1))), RM.vec_take_drop_append(c, z))
def mat_flatten_len(+r: Nat, +c: Nat, +M: Vec.QMat(), hM: Mat.mat_shape(r, c, M)) -> {RM.vec_len(Mat.mat_flatten(M)) == N.nat_mul(r, c) : Nat}:
  match r M hM:
    case 0n Nil{} _: {==}
    case 0n Con{_, t} B.AndIntro{h0, _}: B.Empty.elim({RM.vec_len(Mat.mat_flatten(M)) == 0n : Nat}, N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t), h0))
    case 1n+r1 Nil{} B.AndIntro{h0, _}: B.Empty.elim({0n == N.nat_mul(1n+r1, c) : Nat}, N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+row, +rest} B.AndIntro{hl, B.AndIntro{hrow, hrest}}: Equal.trans(Nat, RM.vec_len(Vec.list_append(B.Q, row, Mat.mat_flatten(rest))), Nat.add(RM.vec_len(row), RM.vec_len(Mat.mat_flatten(rest))), Nat.add(c, N.nat_mul(r1, c)),
      Vec.list_len_append(B.Q, row, Mat.mat_flatten(rest)), N.nat_add_cong(RM.vec_len(row), c, RM.vec_len(Mat.mat_flatten(rest)), N.nat_mul(r1, c), hrow, mat_flatten_len(r1, c, rest, B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), rest), r1, hl), hrest})))

def vec_block_apply_col0(+r: Nat, +c1: Nat, +M: Vec.QMat(), hM: Mat.mat_shape(r, 1n+c1, M)) ->
  Vec.qvec_eq(vec_block_apply(r, 1n+c1, basis_row(1n+c1, 0n), Mat.mat_flatten(M)), Vec.mat_col0(M)):
  match r M hM:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, t} B.AndIntro{h0, _}: B.Empty.elim(Vec.qvec_eq(Nil{}, Vec.mat_col0(M)), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t), h0))
    case 1n+r1 Nil{} B.AndIntro{h0, _}: B.Empty.elim(Vec.qvec_eq(vec_block_apply(1n+r1, 1n+c1, basis_row(1n+c1, 0n), Nil{}), Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{Nil{}, _} B.AndIntro{_, B.AndIntro{h0, _}}: B.Empty.elim(Vec.qvec_eq(vec_block_apply(1n+r1, 1n+c1, basis_row(1n+c1, 0n), Mat.mat_flatten(M)), Vec.mat_col0(M)), N.nat_zero_ne_succ(c1, h0))
    case 1n+r1 Con{Con{+x, +xs}, +rest} B.AndIntro{hl, B.AndIntro{+hrow, hrest}}:
      +B0 = basis_row(1n+c1, 0n); +fM = Mat.mat_flatten(Con{Con{x, xs}, rest})
      B.AndIntro{B.Eq.subst(Vec.QVec(), t => B.Q.eq(Vec.qdot(Mat.qvec_basis(1n+c1, 0n), t), x), Con{x, xs}, RM.vec_take(1n+c1, fM), Equal.sym(Vec.QVec(), RM.vec_take(1n+c1, fM), Con{x, xs}, RM.vec_take_append(1n+c1, Con{x, xs}, Mat.mat_flatten(rest), hrow)), RM.qdot_basis0(c1, x, xs)),
        B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(vec_block_apply(r1, 1n+c1, B0, t), Vec.mat_col0(rest)), Mat.mat_flatten(rest), RM.vec_drop(1n+c1, fM), Equal.sym(Vec.QVec(), RM.vec_drop(1n+c1, fM), Mat.mat_flatten(rest), RM.vec_drop_append(1n+c1, Con{x, xs}, Mat.mat_flatten(rest), hrow)),
          vec_block_apply_col0(r1, c1, rest, B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), rest), r1, hl), hrest}))}
def vec_block_apply_col_s(+r: Nat, +c1: Nat, +a: Nat, +M: Vec.QMat(), hM: Mat.mat_shape(r, 1n+c1, M)) ->
  Vec.qvec_eq(vec_block_apply(r, 1n+c1, basis_row(1n+c1, 1n+a), Mat.mat_flatten(M)), vec_block_apply(r, c1, basis_row(c1, a), Mat.mat_flatten(Vec.mat_drop_col0(M)))):
  match r M hM:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, t} B.AndIntro{h0, _}: B.Empty.elim(Vec.qvec_eq(Nil{}, Nil{}), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t), h0))
    case 1n+r1 Nil{} B.AndIntro{h0, _}: B.Empty.elim(Vec.qvec_eq(vec_block_apply(1n+r1, 1n+c1, basis_row(1n+c1, 1n+a), Nil{}), vec_block_apply(1n+r1, c1, basis_row(c1, a), Nil{})), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{Nil{}, _} B.AndIntro{_, B.AndIntro{h0, _}}: B.Empty.elim(Vec.qvec_eq(vec_block_apply(1n+r1, 1n+c1, basis_row(1n+c1, 1n+a), Mat.mat_flatten(M)), vec_block_apply(1n+r1, c1, basis_row(c1, a), Mat.mat_flatten(Vec.mat_drop_col0(M)))), N.nat_zero_ne_succ(c1, h0))
    case 1n+r1 Con{Con{+x, +xs}, +rest} B.AndIntro{hl, B.AndIntro{+hrow, hrest}}:
      +B1 = basis_row(1n+c1, 1n+a); +B0 = basis_row(c1, a); +fM = Mat.mat_flatten(Con{Con{x, xs}, rest}); +fMd = Mat.mat_flatten(Con{xs, Vec.mat_drop_col0(rest)})
      +hxs = N.nat_succ_inj(RM.vec_len(xs), c1, hrow)
      +hh = B.Eq.subst(Vec.QVec(), t => B.Q.eq(Vec.qdot(Mat.qvec_basis(1n+c1, 1n+a), RM.vec_take(1n+c1, fM)), Vec.qdot(Mat.qvec_basis(c1, a), t)), xs, RM.vec_take(c1, fMd), Equal.sym(Vec.QVec(), RM.vec_take(c1, fMd), xs, RM.vec_take_append(c1, xs, Mat.mat_flatten(Vec.mat_drop_col0(rest)), hxs)),
        B.Eq.subst(Vec.QVec(), t => B.Q.eq(Vec.qdot(Mat.qvec_basis(1n+c1, 1n+a), t), Vec.qdot(Mat.qvec_basis(c1, a), xs)), Con{x, xs}, RM.vec_take(1n+c1, fM), Equal.sym(Vec.QVec(), RM.vec_take(1n+c1, fM), Con{x, xs}, RM.vec_take_append(1n+c1, Con{x, xs}, Mat.mat_flatten(rest), hrow)), RM.q_zero_mul_add_r(x, Vec.qdot(Mat.qvec_basis(c1, a), xs))))
      +ht = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(vec_block_apply(r1, 1n+c1, B1, RM.vec_drop(1n+c1, fM)), vec_block_apply(r1, c1, B0, t)), Mat.mat_flatten(Vec.mat_drop_col0(rest)), RM.vec_drop(c1, fMd), Equal.sym(Vec.QVec(), RM.vec_drop(c1, fMd), Mat.mat_flatten(Vec.mat_drop_col0(rest)), RM.vec_drop_append(c1, xs, Mat.mat_flatten(Vec.mat_drop_col0(rest)), hxs)),
        B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(vec_block_apply(r1, 1n+c1, B1, t), vec_block_apply(r1, c1, B0, Mat.mat_flatten(Vec.mat_drop_col0(rest)))), Mat.mat_flatten(rest), RM.vec_drop(1n+c1, fM), Equal.sym(Vec.QVec(), RM.vec_drop(1n+c1, fM), Mat.mat_flatten(rest), RM.vec_drop_append(1n+c1, Con{x, xs}, Mat.mat_flatten(rest), hrow)),
          vec_block_apply_col_s(r1, c1, a, rest, B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), rest), r1, hl), hrest})))
      B.AndIntro{hh, ht}
def mat_vec_swap_rect_shift(+r: Nat, +c1: Nat, +rem: Nat, +a: Nat, +M: Vec.QMat(), +hM: Mat.mat_shape(r, 1n+c1, M)) ->
  Vec.qvec_eq(RM.mat_vec(mat_swap_rect(r, 1n+c1, rem, 1n+a), Mat.mat_flatten(M)), RM.mat_vec(mat_swap_rect(r, c1, rem, a), Mat.mat_flatten(Vec.mat_drop_col0(M)))):
  match rem:
    case 0n: Unit{}
    case 1n+r1:
      +Md = Vec.mat_drop_col0(M); +hMd = {B.AndIntro{Equal.trans(Nat, Vec.list_len(Vec.QVec(), Md), Vec.list_len(Vec.QVec(), M), r, Vec.mat_drop_col0_len(M), shape_rows(r, 1n+c1, M, hM)), Vec.mat_drop_col0_all_len(c1, M, shape_all(r, 1n+c1, M, hM))} : Mat.mat_shape(r, c1, Md)}
      +B1 = basis_row(1n+c1, 1n+a); +B0 = basis_row(c1, a); +fM = Mat.mat_flatten(M); +fMd = Mat.mat_flatten(Md)
      +D1 = diag_blocks(r, B1); +R1 = mat_swap_rect(r, 1n+c1, r1, 1n+(1n+a)); +D0 = diag_blocks(r, B0); +R0 = mat_swap_rect(r, c1, r1, 1n+a)
      +hh = Vec.qvec_eq_t3(RM.mat_vec(D1, fM), vec_block_apply(r, 1n+c1, B1, fM), vec_block_apply(r, c1, B0, fMd), RM.mat_vec(D0, fMd),
        mat_vec_diag_blocks(r, 1n, 1n+c1, B1, basis_row_shape(1n+c1, 1n+a), fM, mat_flatten_len(r, 1n+c1, M, hM)),
        vec_block_apply_col_s(r, c1, a, M, hM), Vec.qvec_eq_sym(RM.mat_vec(D0, fMd), vec_block_apply(r, c1, B0, fMd), mat_vec_diag_blocks(r, 1n, c1, B0, basis_row_shape(c1, a), fMd, mat_flatten_len(r, c1, Md, hMd))))
      Vec.qvec_eq_t3(RM.mat_vec(Vec.list_append(Vec.QVec(), D1, R1), fM), Vec.list_append(B.Q, RM.mat_vec(D1, fM), RM.mat_vec(R1, fM)), Vec.list_append(B.Q, RM.mat_vec(D0, fMd), RM.mat_vec(R0, fMd)), RM.mat_vec(Vec.list_append(Vec.QVec(), D0, R0), fMd),
        Vec.qvec_eq_of_eq(RM.mat_vec(Vec.list_append(Vec.QVec(), D1, R1), fM), Vec.list_append(B.Q, RM.mat_vec(D1, fM), RM.mat_vec(R1, fM)), mat_vec_append(D1, R1, fM)),
        qvec_eq_append(RM.mat_vec(D1, fM), RM.mat_vec(D0, fMd), RM.mat_vec(R1, fM), RM.mat_vec(R0, fMd), hh, mat_vec_swap_rect_shift(r, c1, r1, 1n+a, M, hM)),
        Vec.qvec_eq_sym(RM.mat_vec(Vec.list_append(Vec.QVec(), D0, R0), fMd), Vec.list_append(B.Q, RM.mat_vec(D0, fMd), RM.mat_vec(R0, fMd)), Vec.qvec_eq_of_eq(RM.mat_vec(Vec.list_append(Vec.QVec(), D0, R0), fMd), Vec.list_append(B.Q, RM.mat_vec(D0, fMd), RM.mat_vec(R0, fMd)), mat_vec_append(D0, R0, fMd))))
def mat_vec_swap_rect_flatten(+r: Nat, +c: Nat, +M: Vec.QMat(), hM: Mat.mat_shape(r, c, M)) -> Vec.qvec_eq(RM.mat_vec(mat_swap_rect(r, c, c, 0n), Mat.mat_flatten(M)), Mat.mat_flatten(Mat.mat_transpose(c, M))):
  match c hM:
    case 0n _: Unit{}
    case 1n+c1 +hM1:
      +Md = Vec.mat_drop_col0(M); +hMd = {B.AndIntro{Equal.trans(Nat, Vec.list_len(Vec.QVec(), Md), Vec.list_len(Vec.QVec(), M), r, Vec.mat_drop_col0_len(M), shape_rows(r, 1n+c1, M, hM1)), Vec.mat_drop_col0_all_len(c1, M, shape_all(r, 1n+c1, M, hM1))} : Mat.mat_shape(r, c1, Md)}
      +B0 = basis_row(1n+c1, 0n); +D0 = diag_blocks(r, B0); +R0 = mat_swap_rect(r, 1n+c1, c1, 1n); +fM = Mat.mat_flatten(M)
      +hh = Vec.qvec_eq_trans(RM.mat_vec(D0, fM), vec_block_apply(r, 1n+c1, B0, fM), Vec.mat_col0(M),
        mat_vec_diag_blocks(r, 1n, 1n+c1, B0, basis_row_shape(1n+c1, 0n), fM, mat_flatten_len(r, 1n+c1, M, hM1)), vec_block_apply_col0(r, c1, M, hM1))
      +ht = Vec.qvec_eq_trans(RM.mat_vec(R0, fM), RM.mat_vec(mat_swap_rect(r, c1, c1, 0n), Mat.mat_flatten(Md)), Mat.mat_flatten(Mat.mat_transpose(c1, Md)), mat_vec_swap_rect_shift(r, c1, c1, 0n, M, hM1), mat_vec_swap_rect_flatten(r, c1, Md, hMd))
      Vec.qvec_eq_trans(RM.mat_vec(Vec.list_append(Vec.QVec(), D0, R0), fM), Vec.list_append(B.Q, RM.mat_vec(D0, fM), RM.mat_vec(R0, fM)), Vec.list_append(B.Q, Vec.mat_col0(M), Mat.mat_flatten(Mat.mat_transpose(c1, Md))),
        Vec.qvec_eq_of_eq(RM.mat_vec(Vec.list_append(Vec.QVec(), D0, R0), fM), Vec.list_append(B.Q, RM.mat_vec(D0, fM), RM.mat_vec(R0, fM)), mat_vec_append(D0, R0, fM)),
        qvec_eq_append(RM.mat_vec(D0, fM), Vec.mat_col0(M), RM.mat_vec(R0, fM), Mat.mat_flatten(Mat.mat_transpose(c1, Md)), hh, ht))

def mat_swap_sym(+d: Nat) -> Mat.mat_eq(Mat.mat_transpose(N.nat_mul(d, d), mat_swap(d)), mat_swap(d)):
  mat_sym_of_self_adjoint(~Nat, ~(+k => N.nat_mul(k, k)), ~mat_swap, ~mat_swap_shape, ~(+k => +u => +v => +hu => +hv =>
    +S = mat_swap(k); +A = vec_unflatten(k, k, u); +Bm = vec_unflatten(k, k, v); +hA = vec_unflatten_shape(k, k, u, hu); +hB = vec_unflatten_shape(k, k, v, hv)
    +At = Mat.mat_transpose(k, A); +Bt = Mat.mat_transpose(k, Bm); +hAt = Mat.mat_shape_transpose(k, k, A, hA); +hBt = Mat.mat_shape_transpose(k, k, Bm, hB)
    +fA = Mat.mat_flatten(A); +fB = Mat.mat_flatten(Bm)
    +hABt = Equal.trans(Nat, Vec.list_len(Vec.QVec(), A), k, Vec.list_len(Vec.QVec(), Bt), shape_rows(k, k, A, hA), Equal.sym(Nat, Vec.list_len(Vec.QVec(), Bt), k, shape_rows(k, k, Bt, hBt)))
    +hAtB = Equal.trans(Nat, Vec.list_len(Vec.QVec(), At), k, Vec.list_len(Vec.QVec(), Bm), shape_rows(k, k, At, hAt), Equal.sym(Nat, Vec.list_len(Vec.QVec(), Bm), k, shape_rows(k, k, Bm, hB)))
    +hmd = B.Q.eq_t3(Vec.qdot(fA, Mat.mat_flatten(Bt)), Mat.mat_dot(A, Bt), Mat.mat_dot(At, Bm), Vec.qdot(Mat.mat_flatten(At), fB),
      B.Q.eq_sym(Mat.mat_dot(A, Bt), Vec.qdot(fA, Mat.mat_flatten(Bt)), Mat.mat_dot_eq_qdot_flatten(k, A, Bt, hABt, shape_all(k, k, A, hA), shape_all(k, k, Bt, hBt))),
      B.Eq.subst(Vec.QMat(), t => B.Q.eq(Mat.mat_dot(A, Bt), Mat.mat_dot(At, t)), Mat.mat_transpose(k, Bt), Bm, Mat.mat_transpose_involutive_eq(k, k, Bm, hB),
        B.Q.eq_sym(Mat.mat_dot(At, Mat.mat_transpose(k, Bt)), Mat.mat_dot(A, Bt), Mat.mat_dot_transpose(k, A, Bt, hABt, shape_all(k, k, A, hA), shape_all(k, k, Bt, hBt)))),
      Mat.mat_dot_eq_qdot_flatten(k, At, Bm, hAtB, shape_all(k, k, At, hAt), shape_all(k, k, Bm, hB)))
    +hmid = B.Q.eq_t3(Vec.qdot(fA, RM.mat_vec(S, fB)), Vec.qdot(fA, Mat.mat_flatten(Bt)), Vec.qdot(Mat.mat_flatten(At), fB), Vec.qdot(RM.mat_vec(S, fA), fB),
      Vec.qdot_congr(fA, fA, RM.mat_vec(S, fB), Mat.mat_flatten(Bt), Vec.qvec_eq_refl(fA), mat_vec_swap_rect_flatten(k, k, Bm, hB)), hmd,
      Vec.qdot_congr(Mat.mat_flatten(At), RM.mat_vec(S, fA), fB, fB, Vec.qvec_eq_sym(RM.mat_vec(S, fA), Mat.mat_flatten(At), mat_vec_swap_rect_flatten(k, k, A, hA)), Vec.qvec_eq_refl(fB)))
    B.Eq.subst(Vec.QVec(), t => B.Q.eq(Vec.qdot(u, RM.mat_vec(S, t)), Vec.qdot(RM.mat_vec(S, u), t)), fB, v, mat_flatten_unflatten(k, k, v, hv),
      B.Eq.subst(Vec.QVec(), t => B.Q.eq(Vec.qdot(t, RM.mat_vec(S, fB)), Vec.qdot(RM.mat_vec(S, t), fB)), fA, u, mat_flatten_unflatten(k, k, u, hu), hmid))), d)

def mat_swap_inv(+d: Nat) -> Mat.mat_eq(Mat.mat_mul(N.nat_mul(d, d), mat_swap(d), mat_swap(d)), Mat.mat_id(N.nat_mul(d, d))):
  mat_inv_of_mat_vec(~Nat, ~(+k => N.nat_mul(k, k)), ~mat_swap, ~mat_swap_shape, ~(+k => +x => +hx =>
    +S = mat_swap(k); +M = vec_unflatten(k, k, x); +hM = vec_unflatten_shape(k, k, x, hx); +Mt = Mat.mat_transpose(k, M); +hMt = Mat.mat_shape_transpose(k, k, M, hM)
    +h1 = Vec.qvec_eq_t3(RM.mat_vec(S, RM.mat_vec(S, Mat.mat_flatten(M))), RM.mat_vec(S, Mat.mat_flatten(Mt)), Mat.mat_flatten(Mat.mat_transpose(k, Mt)), Mat.mat_flatten(M),
      RM.mat_vec_congr(S, S, RM.mat_vec(S, Mat.mat_flatten(M)), Mat.mat_flatten(Mt), Mat.mat_eq_refl(S), mat_vec_swap_rect_flatten(k, k, M, hM)), mat_vec_swap_rect_flatten(k, k, Mt, hMt),
      Vec.qvec_eq_of_eq(Mat.mat_flatten(Mat.mat_transpose(k, Mt)), Mat.mat_flatten(M), Equal.cong(Vec.QMat(), Vec.QVec(), Mat.mat_flatten, Mat.mat_transpose(k, Mt), M, Mat.mat_transpose_involutive_eq(k, k, M, hM))))
    B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.mat_vec(S, RM.mat_vec(S, t)), t), Mat.mat_flatten(M), x, mat_flatten_unflatten(k, k, x, hx), h1)), d)

def mat_flatten_kron_col_row(+u: Vec.QVec(), +v: Vec.QVec()) -> {Mat.mat_flatten(mat_kron_col(u, Con{v, Nil{}})) == vec_kron(u, v) : Vec.QVec()}:
  match u:
    case Nil{}: {==}
    case Con{+a, +us}: Equal.cong(Vec.QVec(), Vec.QVec(), s => Vec.list_append(B.Q, Vec.qvec_scale(a, v), s), Mat.mat_flatten(mat_kron_col(us, Con{v, Nil{}})), vec_kron(us, v), mat_flatten_kron_col_row(us, v))
def vec_kron_singleton_r(+u: Vec.QVec(), +c: B.Q) -> Vec.qvec_eq(vec_kron(u, Con{c, Nil{}}), Vec.qvec_scale(c, u)):
  match u:
    case Nil{}: Unit{}
    case Con{+a, +us}: B.AndIntro{B.Q.mul_comm(a, c), vec_kron_singleton_r(us, c)}
def mat_flatten_kron_row_col_t(+d: Nat, +u: Vec.QVec(), +v: Vec.QVec(), hv: {RM.vec_len(v) == d : Nat}) -> Vec.qvec_eq(Mat.mat_flatten(mat_kron_row(u, Mat.mat_transpose(d, Con{v, Nil{}}))), vec_kron(v, u)):
  match d v hv:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, xs} h0: B.Empty.elim(Vec.qvec_eq(Nil{}, vec_kron(v, u)), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+d1 Nil{} h0: B.Empty.elim(Vec.qvec_eq(Mat.mat_flatten(mat_kron_row(u, Mat.mat_transpose(1n+d1, Con{Nil{}, Nil{}}))), Nil{}), N.nat_zero_ne_succ(d1, h0))
    case 1n+d1 Con{+c, +cs} h1: qvec_eq_append(vec_kron(u, Con{c, Nil{}}), Vec.qvec_scale(c, u), Mat.mat_flatten(mat_kron_row(u, Mat.mat_transpose(d1, Con{cs, Nil{}}))), vec_kron(cs, u), vec_kron_singleton_r(u, c), mat_flatten_kron_row_col_t(d1, u, cs, N.nat_succ_inj(RM.vec_len(cs), d1, h1)))
def mat_swap_kron(+d: Nat, +u: Vec.QVec(), +v: Vec.QVec(), +hu: {RM.vec_len(u) == d : Nat}, +hv: {RM.vec_len(v) == d : Nat}) -> Vec.qvec_eq(RM.mat_vec(mat_swap(d), vec_kron(u, v)), vec_kron(v, u)):
  +M = mat_kron_col(u, Con{v, Nil{}})
  +hM = {B.AndIntro{N.nat_eq_t3(Vec.list_len(Vec.QVec(), M), N.nat_mul(RM.vec_len(u), 1n), RM.vec_len(u), d, mat_kron_col_len(u, Con{v, Nil{}}), N.nat_mul_one_r(RM.vec_len(u)), hu), mat_kron_col_all_len(d, u, Con{v, Nil{}}, B.AndIntro{hv, Unit{}})} : Mat.mat_shape(d, d, M)}
  +h1 = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.mat_vec(mat_swap(d), t), Mat.mat_flatten(Mat.mat_transpose(d, M))), Mat.mat_flatten(M), vec_kron(u, v), mat_flatten_kron_col_row(u, v), mat_vec_swap_rect_flatten(d, d, M, hM))
  +h2 = Vec.qvec_eq_of_eq(Mat.mat_flatten(Mat.mat_transpose(d, M)), Mat.mat_flatten(mat_kron_row(u, Mat.mat_transpose(d, Con{v, Nil{}}))), Equal.cong(Vec.QMat(), Vec.QVec(), Mat.mat_flatten, Mat.mat_transpose(d, M), mat_kron_row(u, Mat.mat_transpose(d, Con{v, Nil{}})), mat_transpose_kron_col(d, u, Con{v, Nil{}}, B.AndIntro{hv, Unit{}})))
  Vec.qvec_eq_t3(RM.mat_vec(mat_swap(d), vec_kron(u, v)), Mat.mat_flatten(Mat.mat_transpose(d, M)), Mat.mat_flatten(mat_kron_row(u, Mat.mat_transpose(d, Con{v, Nil{}}))), vec_kron(v, u), h1, h2, mat_flatten_kron_row_col_t(d, u, v, hv))
def mat_swap_ones(+d: Nat) -> Vec.qvec_eq(RM.mat_vec(mat_swap(d), RM.vec_ones(N.nat_mul(d, d))), RM.vec_ones(N.nat_mul(d, d))):
  +od = RM.vec_ones(d); +odd = RM.vec_ones(N.nat_mul(d, d)); +hko = Vec.qvec_eq_trans(vec_kron(od, od), RM.vec_lift(d, od), odd, vec_kron_ones_r(od, d), Vec.qvec_eq_of_eq(RM.vec_lift(d, od), odd, RM.vec_lift_ones(d, d)))
  Vec.qvec_eq_t3(RM.mat_vec(mat_swap(d), odd), RM.mat_vec(mat_swap(d), vec_kron(od, od)), vec_kron(od, od), odd,
    RM.mat_vec_congr(mat_swap(d), mat_swap(d), odd, vec_kron(od, od), Mat.mat_eq_refl(mat_swap(d)), Vec.qvec_eq_sym(vec_kron(od, od), odd, hko)), mat_swap_kron(d, od, od, RM.vec_ones_len(d), RM.vec_ones_len(d)), hko)
def mat_swap_lift_bilinear(+d: Nat, +x: Vec.QVec(), +y: Vec.QVec(), +hx: {RM.vec_len(x) == d : Nat}, +hy: {RM.vec_len(y) == d : Nat}) ->
  B.Q.eq(Vec.qdot(RM.vec_lift(d, x), RM.mat_vec(mat_swap(d), RM.vec_lift(d, y))), B.Q.mul(RM.vec_sum(x), RM.vec_sum(y))):
  +od = RM.vec_ones(d); +hod = RM.vec_ones_len(d)
  +h1 = Vec.qdot_congr(RM.vec_lift(d, x), vec_kron(x, od), RM.mat_vec(mat_swap(d), RM.vec_lift(d, y)), vec_kron(od, y), Vec.qvec_eq_sym(vec_kron(x, od), RM.vec_lift(d, x), vec_kron_ones_r(x, d)),
    Vec.qvec_eq_trans(RM.mat_vec(mat_swap(d), RM.vec_lift(d, y)), RM.mat_vec(mat_swap(d), vec_kron(y, od)), vec_kron(od, y),
      RM.mat_vec_congr(mat_swap(d), mat_swap(d), RM.vec_lift(d, y), vec_kron(y, od), Mat.mat_eq_refl(mat_swap(d)), Vec.qvec_eq_sym(vec_kron(y, od), RM.vec_lift(d, y), vec_kron_ones_r(y, d))), mat_swap_kron(d, y, od, hy, hod)))
  B.Q.eq_t3(Vec.qdot(RM.vec_lift(d, x), RM.mat_vec(mat_swap(d), RM.vec_lift(d, y))), Vec.qdot(vec_kron(x, od), vec_kron(od, y)), B.Q.mul(Vec.qdot(x, od), Vec.qdot(od, y)), B.Q.mul(RM.vec_sum(x), RM.vec_sum(y)),
    h1, qdot_vec_kron(x, od, od, y, Equal.trans(Nat, RM.vec_len(x), d, RM.vec_len(od), hx, Equal.sym(Nat, RM.vec_len(od), d, hod)), Equal.trans(Nat, RM.vec_len(od), d, RM.vec_len(y), hod, Equal.sym(Nat, RM.vec_len(y), d, hy))),
    B.Q.mul_congr(Vec.qdot(x, od), RM.vec_sum(x), Vec.qdot(od, y), RM.vec_sum(y), B.Q.eq_sym(RM.vec_sum(x), Vec.qdot(x, od), RM.vec_sum_eq_qdot_ones(d, x, hx)),
      B.Q.eq_trans(Vec.qdot(od, y), Vec.qdot(y, od), RM.vec_sum(y), Vec.qdot_comm(od, y), B.Q.eq_sym(RM.vec_sum(y), Vec.qdot(y, od), RM.vec_sum_eq_qdot_ones(d, y, hy)))))

# --- 3. Zig-Zag Product Construction (`rot_zigzag_step` & `rot_zigzag`) ---

def vec_lift_append(+d: Nat, +u: Vec.QVec(), +v: Vec.QVec()) -> {RM.vec_lift(d, Vec.list_append(B.Q, u, v)) == Vec.list_append(B.Q, RM.vec_lift(d, u), RM.vec_lift(d, v)) : Vec.QVec()}:
  match u:
    case Nil{}: {==}
    case Con{+x, +xs}: Equal.trans(Vec.QVec(), Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, Vec.list_append(B.Q, xs, v))), Vec.list_append(B.Q, RM.vec_const(d, x), Vec.list_append(B.Q, RM.vec_lift(d, xs), RM.vec_lift(d, v))),
      Vec.list_append(B.Q, Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, xs)), RM.vec_lift(d, v)),
      Equal.cong(Vec.QVec(), Vec.QVec(), s => Vec.list_append(B.Q, RM.vec_const(d, x), s), RM.vec_lift(d, Vec.list_append(B.Q, xs, v)), Vec.list_append(B.Q, RM.vec_lift(d, xs), RM.vec_lift(d, v)), vec_lift_append(d, xs, v)),
      Equal.sym(Vec.QVec(), Vec.list_append(B.Q, Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, xs)), RM.vec_lift(d, v)), Vec.list_append(B.Q, RM.vec_const(d, x), Vec.list_append(B.Q, RM.vec_lift(d, xs), RM.vec_lift(d, v))), list_append_assoc(B.Q, RM.vec_const(d, x), RM.vec_lift(d, xs), RM.vec_lift(d, v))))
def vec_lift_const(+d1: Nat, +d2: Nat, +c: B.Q) -> {RM.vec_lift(d2, RM.vec_const(d1, c)) == RM.vec_const(N.nat_mul(d1, d2), c) : Vec.QVec()}:
  match d1:
    case 0n: {==}
    case 1n+k: Equal.trans(Vec.QVec(), Vec.list_append(B.Q, RM.vec_const(d2, c), RM.vec_lift(d2, RM.vec_const(k, c))), Vec.list_append(B.Q, RM.vec_const(d2, c), RM.vec_const(N.nat_mul(k, d2), c)), RM.vec_const(Nat.add(d2, N.nat_mul(k, d2)), c),
      Equal.cong(Vec.QVec(), Vec.QVec(), s => Vec.list_append(B.Q, RM.vec_const(d2, c), s), RM.vec_lift(d2, RM.vec_const(k, c)), RM.vec_const(N.nat_mul(k, d2), c), vec_lift_const(k, d2, c)), RM.vec_const_append(d2, N.nat_mul(k, d2), c))
def vec_lift_mul(+d1: Nat, +d2: Nat, +f: Vec.QVec()) -> {RM.vec_lift(N.nat_mul(d1, d2), f) == RM.vec_lift(d2, RM.vec_lift(d1, f)) : Vec.QVec()}:
  match f:
    case Nil{}: {==}
    case Con{+x, +xs}: Equal.trans(Vec.QVec(), Vec.list_append(B.Q, RM.vec_const(N.nat_mul(d1, d2), x), RM.vec_lift(N.nat_mul(d1, d2), xs)),
      Vec.list_append(B.Q, RM.vec_lift(d2, RM.vec_const(d1, x)), RM.vec_lift(d2, RM.vec_lift(d1, xs))), RM.vec_lift(d2, Vec.list_append(B.Q, RM.vec_const(d1, x), RM.vec_lift(d1, xs))),
      app_cong(B.Q, RM.vec_const(N.nat_mul(d1, d2), x), RM.vec_lift(d2, RM.vec_const(d1, x)), RM.vec_lift(N.nat_mul(d1, d2), xs), RM.vec_lift(d2, RM.vec_lift(d1, xs)),
        Equal.sym(Vec.QVec(), RM.vec_lift(d2, RM.vec_const(d1, x)), RM.vec_const(N.nat_mul(d1, d2), x), vec_lift_const(d1, d2, x)), vec_lift_mul(d1, d2, xs)),
      Equal.sym(Vec.QVec(), RM.vec_lift(d2, Vec.list_append(B.Q, RM.vec_const(d1, x), RM.vec_lift(d1, xs))), Vec.list_append(B.Q, RM.vec_lift(d2, RM.vec_const(d1, x)), RM.vec_lift(d2, RM.vec_lift(d1, xs))), vec_lift_append(d2, RM.vec_const(d1, x), RM.vec_lift(d1, xs))))
def vec_lift_split(+m: Nat, +r: Nat, +d: Nat, +f: Vec.QVec(), hf: {RM.vec_len(f) == Nat.add(m, r) : Nat}) ->
  {RM.vec_lift(d, f) == Vec.list_append(B.Q, RM.vec_lift(d, RM.vec_take(m, f)), RM.vec_lift(d, RM.vec_drop(m, f))) : Vec.QVec()}:
  Equal.trans(Vec.QVec(), RM.vec_lift(d, f), RM.vec_lift(d, Vec.list_append(B.Q, RM.vec_take(m, f), RM.vec_drop(m, f))), Vec.list_append(B.Q, RM.vec_lift(d, RM.vec_take(m, f)), RM.vec_lift(d, RM.vec_drop(m, f))),
    Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_lift(d, s), f, Vec.list_append(B.Q, RM.vec_take(m, f), RM.vec_drop(m, f)), Equal.sym(Vec.QVec(), Vec.list_append(B.Q, RM.vec_take(m, f), RM.vec_drop(m, f)), f, RM.vec_take_drop_append(m, f))),
    vec_lift_append(d, RM.vec_take(m, f), RM.vec_drop(m, f)))
def vec_take_lift(+m: Nat, +r: Nat, +d: Nat, +f: Vec.QVec(), +hf: {RM.vec_len(f) == Nat.add(m, r) : Nat}) -> {RM.vec_take(N.nat_mul(m, d), RM.vec_lift(d, f)) == RM.vec_lift(d, RM.vec_take(m, f)) : Vec.QVec()}:
  Equal.trans(Vec.QVec(), RM.vec_take(N.nat_mul(m, d), RM.vec_lift(d, f)), RM.vec_take(N.nat_mul(m, d), Vec.list_append(B.Q, RM.vec_lift(d, RM.vec_take(m, f)), RM.vec_lift(d, RM.vec_drop(m, f)))), RM.vec_lift(d, RM.vec_take(m, f)),
    Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_take(N.nat_mul(m, d), s), RM.vec_lift(d, f), Vec.list_append(B.Q, RM.vec_lift(d, RM.vec_take(m, f)), RM.vec_lift(d, RM.vec_drop(m, f))), vec_lift_split(m, r, d, f, hf)),
    RM.vec_take_append(N.nat_mul(m, d), RM.vec_lift(d, RM.vec_take(m, f)), RM.vec_lift(d, RM.vec_drop(m, f)), RM.vec_lift_len_of(m, d, RM.vec_take(m, f), RM.vec_take_len(m, r, f, hf))))
def vec_drop_lift(+m: Nat, +r: Nat, +d: Nat, +f: Vec.QVec(), +hf: {RM.vec_len(f) == Nat.add(m, r) : Nat}) -> {RM.vec_drop(N.nat_mul(m, d), RM.vec_lift(d, f)) == RM.vec_lift(d, RM.vec_drop(m, f)) : Vec.QVec()}:
  Equal.trans(Vec.QVec(), RM.vec_drop(N.nat_mul(m, d), RM.vec_lift(d, f)), RM.vec_drop(N.nat_mul(m, d), Vec.list_append(B.Q, RM.vec_lift(d, RM.vec_take(m, f)), RM.vec_lift(d, RM.vec_drop(m, f)))), RM.vec_lift(d, RM.vec_drop(m, f)),
    Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_drop(N.nat_mul(m, d), s), RM.vec_lift(d, f), Vec.list_append(B.Q, RM.vec_lift(d, RM.vec_take(m, f)), RM.vec_lift(d, RM.vec_drop(m, f))), vec_lift_split(m, r, d, f, hf)),
    RM.vec_drop_append(N.nat_mul(m, d), RM.vec_lift(d, RM.vec_take(m, f)), RM.vec_lift(d, RM.vec_drop(m, f)), RM.vec_lift_len_of(m, d, RM.vec_take(m, f), RM.vec_take_len(m, r, f, hf))))

def vec_avg_append(+n1: Nat, +n2: Nat, +d: Nat, +u: Vec.QVec(), +v: Vec.QVec(), hu: {RM.vec_len(u) == N.nat_mul(n1, d) : Nat}) ->
  {RM.vec_avg(Nat.add(n1, n2), d, Vec.list_append(B.Q, u, v)) == Vec.list_append(B.Q, RM.vec_avg(n1, d, u), RM.vec_avg(n2, d, v)) : Vec.QVec()}:
  match n1 hu:
    case 0n hu0:
      match u hu0:
        case Nil{} _: {==}
        case Con{_, xs} h0: B.Empty.elim({RM.vec_avg(n2, d, Vec.list_append(B.Q, u, v)) == RM.vec_avg(n2, d, v) : Vec.QVec()}, N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+k +hu1:
      +u0 = RM.vec_take(d, u); +ur = RM.vec_drop(d, u); +hu0 = RM.vec_take_len(d, N.nat_mul(k, d), u, hu1); +hur = RM.vec_drop_len(d, N.nat_mul(k, d), u, hu1)
      +ha = Equal.trans(Vec.QVec(), Vec.list_append(B.Q, u, v), Vec.list_append(B.Q, Vec.list_append(B.Q, u0, ur), v), Vec.list_append(B.Q, u0, Vec.list_append(B.Q, ur, v)),
        Equal.cong(Vec.QVec(), Vec.QVec(), s => Vec.list_append(B.Q, s, v), u, Vec.list_append(B.Q, u0, ur), Equal.sym(Vec.QVec(), Vec.list_append(B.Q, u0, ur), u, RM.vec_take_drop_append(d, u))), list_append_assoc(B.Q, u0, ur, v))
      +htk = Equal.trans(Vec.QVec(), RM.vec_take(d, Vec.list_append(B.Q, u, v)), RM.vec_take(d, Vec.list_append(B.Q, u0, Vec.list_append(B.Q, ur, v))), u0, Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_take(d, s), Vec.list_append(B.Q, u, v), Vec.list_append(B.Q, u0, Vec.list_append(B.Q, ur, v)), ha), RM.vec_take_append(d, u0, Vec.list_append(B.Q, ur, v), hu0))
      +hdr = Equal.trans(Vec.QVec(), RM.vec_drop(d, Vec.list_append(B.Q, u, v)), RM.vec_drop(d, Vec.list_append(B.Q, u0, Vec.list_append(B.Q, ur, v))), Vec.list_append(B.Q, ur, v), Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_drop(d, s), Vec.list_append(B.Q, u, v), Vec.list_append(B.Q, u0, Vec.list_append(B.Q, ur, v)), ha), RM.vec_drop_append(d, u0, Vec.list_append(B.Q, ur, v), hu0))
      +ht = Equal.trans(Vec.QVec(), RM.vec_avg(Nat.add(k, n2), d, RM.vec_drop(d, Vec.list_append(B.Q, u, v))), RM.vec_avg(Nat.add(k, n2), d, Vec.list_append(B.Q, ur, v)), Vec.list_append(B.Q, RM.vec_avg(k, d, ur), RM.vec_avg(n2, d, v)),
        Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_avg(Nat.add(k, n2), d, s), RM.vec_drop(d, Vec.list_append(B.Q, u, v)), Vec.list_append(B.Q, ur, v), hdr), vec_avg_append(k, n2, d, ur, v, hur))
      Equal.trans(Vec.QVec(), Con{B.Q.mul(N.q_inv_nat(d), RM.vec_sum(RM.vec_take(d, Vec.list_append(B.Q, u, v)))), RM.vec_avg(Nat.add(k, n2), d, RM.vec_drop(d, Vec.list_append(B.Q, u, v)))},
        Con{B.Q.mul(N.q_inv_nat(d), RM.vec_sum(u0)), RM.vec_avg(Nat.add(k, n2), d, RM.vec_drop(d, Vec.list_append(B.Q, u, v)))}, Con{B.Q.mul(N.q_inv_nat(d), RM.vec_sum(u0)), Vec.list_append(B.Q, RM.vec_avg(k, d, ur), RM.vec_avg(n2, d, v))},
        Equal.cong(Vec.QVec(), Vec.QVec(), s => Con{B.Q.mul(N.q_inv_nat(d), RM.vec_sum(s)), RM.vec_avg(Nat.add(k, n2), d, RM.vec_drop(d, Vec.list_append(B.Q, u, v)))}, RM.vec_take(d, Vec.list_append(B.Q, u, v)), u0, htk),
        Equal.cong(Vec.QVec(), Vec.QVec(), s => Con{B.Q.mul(N.q_inv_nat(d), RM.vec_sum(u0)), s}, RM.vec_avg(Nat.add(k, n2), d, RM.vec_drop(d, Vec.list_append(B.Q, u, v))), Vec.list_append(B.Q, RM.vec_avg(k, d, ur), RM.vec_avg(n2, d, v)), ht))

def vec_block_sum(+k: Nat, +d: Nat, +x: Vec.QVec()) -> Vec.QVec():
  match k:
    case 0n: Nil{}
    case 1n+k1: Con{RM.vec_sum(RM.vec_take(d, x)), vec_block_sum(k1, d, RM.vec_drop(d, x))}
def vec_block_sum_eq_scale_avg(+k: Nat, +d: Nat, +x: Vec.QVec(), +hd: N.NatLe(1n, d)) -> Vec.qvec_eq(vec_block_sum(k, d, x), Vec.qvec_scale(N.q_of_nat(d), RM.vec_avg(k, d, x))):
  match k:
    case 0n: Unit{}
    case 1n+k1:
      B.AndIntro{R.Ring.q_eq_ideal({Con{N.q_of_nat(d), Con{N.q_inv_nat(d), Con{RM.vec_sum(RM.vec_take(d, x)), Nil{}}}} : R.QEnv()}, R.QV{2}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}},
        Con{R.EqHyp{R.QNeg{R.QV{2}}, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, N.q_of_nat_mul_inv(d, hd)}, Nil{}}, {==}), vec_block_sum_eq_scale_avg(k1, d, RM.vec_drop(d, x), hd)}

def qdot_lift_kron_row_swap(+k: Nat, +d: Nat, +rowA: Vec.QVec(), +u: Vec.QVec(), +y: Vec.QVec(), hrow: {RM.vec_len(rowA) == k : Nat}, +hu: {RM.vec_len(u) == d : Nat}, hy: {RM.vec_len(y) == N.nat_mul(k, d) : Nat}) ->
  B.Q.eq(Vec.qdot(RM.vec_lift(d, u), RM.mat_vec(mat_kron_row(rowA, mat_swap(d)), RM.vec_lift(d, y))), B.Q.mul(RM.vec_sum(u), Vec.qdot(rowA, vec_block_sum(k, d, y)))):
  match k rowA hrow hy:
    case 0n Nil{} _ _: B.Q.eq_trans(Vec.qdot(RM.vec_lift(d, u), RM.mat_vec(mat_kron_row(Nil{}, mat_swap(d)), RM.vec_lift(d, y))), B.Q.zero(), B.Q.mul(RM.vec_sum(u), B.Q.zero()),
      Vec.qdot_all_zero_r(RM.vec_lift(d, u), RM.mat_vec(mat_kron_row(Nil{}, mat_swap(d)), RM.vec_lift(d, y)), mat_vec_kron_row_all_zero(Nil{}, mat_swap(d), RM.vec_lift(d, y), Unit{})), B.Q.eq_sym(B.Q.mul(RM.vec_sum(u), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(RM.vec_sum(u))))
    case 0n Con{_, xs} h0 _: B.Empty.elim(B.Q.eq(Vec.qdot(RM.vec_lift(d, u), RM.mat_vec(mat_kron_row(rowA, mat_swap(d)), RM.vec_lift(d, y))), B.Q.mul(RM.vec_sum(u), Vec.qdot(rowA, Nil{}))), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+k1 Nil{} h0 _: B.Empty.elim(B.Q.eq(Vec.qdot(RM.vec_lift(d, u), RM.mat_vec(mat_kron_row(Nil{}, mat_swap(d)), RM.vec_lift(d, y))), B.Q.mul(RM.vec_sum(u), B.Q.zero())), N.nat_zero_ne_succ(k1, h0))
    case 1n+k1 Con{+a, +as} +h1 +hy1:
      +S = mat_swap(d); +dd = N.nat_mul(d, d); +hS = mat_swap_shape(d); +lu = RM.vec_lift(d, u); +y0 = RM.vec_take(d, y); +yr = RM.vec_drop(d, y); +hy0 = RM.vec_take_len(d, N.nat_mul(k1, d), y, hy1)
      +ly0 = RM.vec_lift(d, y0); +lyr = RM.vec_lift(d, yr); +v1 = Vec.qvec_scale(a, RM.mat_vec(S, ly0)); +v2 = RM.mat_vec(mat_kron_row(as, S), lyr)
      +hv12 = N.nat_eq_t3(RM.vec_len(v1), RM.vec_len(RM.mat_vec(S, ly0)), dd, RM.vec_len(v2), Vec.qvec_scale_len(a, RM.mat_vec(S, ly0)), RM.mat_vec_len(dd, dd, S, ly0, hS),
        Equal.sym(Nat, RM.vec_len(v2), dd, RM.mat_vec_len(dd, N.nat_mul(k1, dd), mat_kron_row(as, S), lyr, mat_kron_row_shape(k1, dd, dd, as, S, N.nat_succ_inj(RM.vec_len(as), k1, h1), hS))))
      +hact = Vec.qvec_eq_trans(RM.mat_vec(mat_kron_row(Con{a, as}, S), RM.vec_lift(d, y)), RM.mat_vec(mat_kron_row(Con{a, as}, S), Vec.list_append(B.Q, ly0, lyr)), Vec.qvec_add(v1, v2),
        Vec.qvec_eq_of_eq(RM.mat_vec(mat_kron_row(Con{a, as}, S), RM.vec_lift(d, y)), RM.mat_vec(mat_kron_row(Con{a, as}, S), Vec.list_append(B.Q, ly0, lyr)), Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.mat_vec(mat_kron_row(Con{a, as}, S), s), RM.vec_lift(d, y), Vec.list_append(B.Q, ly0, lyr), vec_lift_split(d, N.nat_mul(k1, d), d, y, hy1))),
        mat_vec_kron_row_cons(a, as, dd, S, ly0, lyr, shape_all(dd, dd, S, hS), RM.vec_lift_len_of(d, d, y0, hy0)))
      +hsplit = B.Q.eq_trans(Vec.qdot(lu, RM.mat_vec(mat_kron_row(Con{a, as}, S), RM.vec_lift(d, y))), Vec.qdot(lu, Vec.qvec_add(v1, v2)), B.Q.add(Vec.qdot(lu, v1), Vec.qdot(lu, v2)),
        Vec.qdot_congr(lu, lu, RM.mat_vec(mat_kron_row(Con{a, as}, S), RM.vec_lift(d, y)), Vec.qvec_add(v1, v2), Vec.qvec_eq_refl(lu), hact), Vec.qdot_add_r(lu, v1, v2, hv12))
      +ht1 = B.Q.eq_trans(Vec.qdot(lu, v1), B.Q.mul(a, Vec.qdot(lu, RM.mat_vec(S, ly0))), B.Q.mul(a, B.Q.mul(RM.vec_sum(u), RM.vec_sum(y0))),
        Vec.qdot_scale_r(a, lu, RM.mat_vec(S, ly0)), B.Q.mul_congr_r(a, Vec.qdot(lu, RM.mat_vec(S, ly0)), B.Q.mul(RM.vec_sum(u), RM.vec_sum(y0)), mat_swap_lift_bilinear(d, u, y0, hu, hy0)))
      +env = {Con{Vec.qdot(lu, RM.mat_vec(mat_kron_row(Con{a, as}, S), RM.vec_lift(d, y))), Con{Vec.qdot(lu, v1), Con{Vec.qdot(lu, v2), Con{a, Con{RM.vec_sum(u), Con{RM.vec_sum(y0), Con{Vec.qdot(as, vec_block_sum(k1, d, yr)), Nil{}}}}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(env, R.QV{0}, R.QMul{R.QV{4}, R.QAdd{R.QMul{R.QV{3}, R.QV{5}}, R.QV{6}}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}, hsplit}, Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{3}, R.QMul{R.QV{4}, R.QV{5}}}, ht1},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{4}, R.QV{6}}, qdot_lift_kron_row_swap(k1, d, as, u, yr, N.nat_succ_inj(RM.vec_len(as), k1, h1), hu, RM.vec_drop_len(d, N.nat_mul(k1, d), y, hy1))}, Nil{}}}}, {==})

def qdot_lift_kron_swap_go(+rA: Nat, +k: Nat, +d: Nat, +A: Vec.QMat(), +y1: Vec.QVec(), +y2: Vec.QVec(), hA: Mat.mat_shape(rA, k, A), hy1: {RM.vec_len(y1) == N.nat_mul(rA, d) : Nat}, +hy2: {RM.vec_len(y2) == N.nat_mul(k, d) : Nat}) ->
  B.Q.eq(Vec.qdot(RM.vec_lift(d, y1), RM.mat_vec(mat_kron(A, mat_swap(d)), RM.vec_lift(d, y2))), Vec.qdot(vec_block_sum(rA, d, y1), RM.mat_vec(A, vec_block_sum(k, d, y2)))):
  match rA A hA hy1:
    case 0n Nil{} _ hy10:
      match y1 hy10:
        case Nil{} _: B.Q.eq_refl(B.Q.zero())
        case Con{_, xs} h0: B.Empty.elim(B.Q.eq(Vec.qdot(RM.vec_lift(d, y1), Nil{}), B.Q.zero()), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 0n Con{_, t} B.AndIntro{h0, _} _: B.Empty.elim(B.Q.eq(Vec.qdot(RM.vec_lift(d, y1), RM.mat_vec(mat_kron(A, mat_swap(d)), RM.vec_lift(d, y2))), B.Q.zero()), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t), h0))
    case 1n+r1 Nil{} B.AndIntro{h0, _} _: B.Empty.elim(B.Q.eq(Vec.qdot(RM.vec_lift(d, y1), Nil{}), Vec.qdot(vec_block_sum(1n+r1, d, y1), Nil{})), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+rowA, +restA} B.AndIntro{hlA, B.AndIntro{+hrowA, hrestA}} +hy11:
      +S = mat_swap(d); +dd = N.nat_mul(d, d); +hS = mat_swap_shape(d); +ly2 = RM.vec_lift(d, y2); +u0 = RM.vec_take(d, y1); +ur = RM.vec_drop(d, y1); +hu0 = RM.vec_take_len(d, N.nat_mul(r1, d), y1, hy11)
      +K1 = mat_kron_row(rowA, S); +K2 = mat_kron(restA, S); +lu0 = RM.vec_lift(d, u0); +lur = RM.vec_lift(d, ur)
      +hlen = Equal.trans(Nat, RM.vec_len(lu0), dd, RM.vec_len(RM.mat_vec(K1, ly2)), RM.vec_lift_len_of(d, d, u0, hu0), Equal.sym(Nat, RM.vec_len(RM.mat_vec(K1, ly2)), dd, RM.mat_vec_len(dd, N.nat_mul(k, dd), K1, ly2, mat_kron_row_shape(k, dd, dd, rowA, S, hrowA, hS))))
      +hsp = B.Q.eq_trans(Vec.qdot(RM.vec_lift(d, y1), RM.mat_vec(Vec.list_append(Vec.QVec(), K1, K2), ly2)), Vec.qdot(Vec.list_append(B.Q, lu0, lur), Vec.list_append(B.Q, RM.mat_vec(K1, ly2), RM.mat_vec(K2, ly2))),
        B.Q.add(Vec.qdot(lu0, RM.mat_vec(K1, ly2)), Vec.qdot(lur, RM.mat_vec(K2, ly2))),
        Vec.qdot_congr(RM.vec_lift(d, y1), Vec.list_append(B.Q, lu0, lur), RM.mat_vec(Vec.list_append(Vec.QVec(), K1, K2), ly2), Vec.list_append(B.Q, RM.mat_vec(K1, ly2), RM.mat_vec(K2, ly2)),
          Vec.qvec_eq_of_eq(RM.vec_lift(d, y1), Vec.list_append(B.Q, lu0, lur), vec_lift_split(d, N.nat_mul(r1, d), d, y1, hy11)), Vec.qvec_eq_of_eq(RM.mat_vec(Vec.list_append(Vec.QVec(), K1, K2), ly2), Vec.list_append(B.Q, RM.mat_vec(K1, ly2), RM.mat_vec(K2, ly2)), mat_vec_append(K1, K2, ly2))),
        Vec.qdot_append(lu0, lur, RM.mat_vec(K1, ly2), RM.mat_vec(K2, ly2), hlen))
      B.Q.eq_trans(Vec.qdot(RM.vec_lift(d, y1), RM.mat_vec(mat_kron(Con{rowA, restA}, S), ly2)), B.Q.add(Vec.qdot(lu0, RM.mat_vec(K1, ly2)), Vec.qdot(lur, RM.mat_vec(K2, ly2))),
        B.Q.add(B.Q.mul(RM.vec_sum(u0), Vec.qdot(rowA, vec_block_sum(k, d, y2))), Vec.qdot(vec_block_sum(r1, d, ur), RM.mat_vec(restA, vec_block_sum(k, d, y2)))), hsp,
        B.Q.add_congr(Vec.qdot(lu0, RM.mat_vec(K1, ly2)), B.Q.mul(RM.vec_sum(u0), Vec.qdot(rowA, vec_block_sum(k, d, y2))), Vec.qdot(lur, RM.mat_vec(K2, ly2)), Vec.qdot(vec_block_sum(r1, d, ur), RM.mat_vec(restA, vec_block_sum(k, d, y2))),
          qdot_lift_kron_row_swap(k, d, rowA, u0, y2, hrowA, hu0, hy2), qdot_lift_kron_swap_go(r1, k, d, restA, ur, y2, B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), restA), r1, hlA), hrestA}, RM.vec_drop_len(d, N.nat_mul(r1, d), y1, hy11), hy2)))

def qdot_lift_kron_swap(+k: Nat, +d: Nat, +hd: N.NatLe(1n, d), +A: Vec.QMat(), +hA: Mat.mat_shape(k, k, A), +y1: Vec.QVec(), +y2: Vec.QVec(), +hy1: {RM.vec_len(y1) == N.nat_mul(k, d) : Nat}, +hy2: {RM.vec_len(y2) == N.nat_mul(k, d) : Nat}) ->
  B.Q.eq(Vec.qdot(RM.vec_lift(d, y1), RM.mat_vec(mat_kron(A, mat_swap(d)), RM.vec_lift(d, y2))), B.Q.mul(N.q_of_nat(N.nat_mul(d, d)), Vec.qdot(RM.vec_avg(k, d, y1), RM.mat_vec(A, RM.vec_avg(k, d, y2))))):
  +qd = N.q_of_nat(d); +a1 = RM.vec_avg(k, d, y1); +a2 = RM.vec_avg(k, d, y2); +b1 = vec_block_sum(k, d, y1); +b2 = vec_block_sum(k, d, y2)
  +h1 = Vec.qdot_congr(b1, Vec.qvec_scale(qd, a1), RM.mat_vec(A, b2), Vec.qvec_scale(qd, RM.mat_vec(A, a2)), vec_block_sum_eq_scale_avg(k, d, y1, hd),
    Vec.qvec_eq_trans(RM.mat_vec(A, b2), RM.mat_vec(A, Vec.qvec_scale(qd, a2)), Vec.qvec_scale(qd, RM.mat_vec(A, a2)), RM.mat_vec_congr(A, A, b2, Vec.qvec_scale(qd, a2), Mat.mat_eq_refl(A), vec_block_sum_eq_scale_avg(k, d, y2, hd)), RM.mat_vec_scale(qd, A, a2)))
  +h2 = B.Q.eq_t3(Vec.qdot(Vec.qvec_scale(qd, a1), Vec.qvec_scale(qd, RM.mat_vec(A, a2))), B.Q.mul(qd, Vec.qdot(a1, Vec.qvec_scale(qd, RM.mat_vec(A, a2)))), B.Q.mul(B.Q.mul(qd, qd), Vec.qdot(a1, RM.mat_vec(A, a2))), B.Q.mul(N.q_of_nat(N.nat_mul(d, d)), Vec.qdot(a1, RM.mat_vec(A, a2))),
    Vec.qdot_scale_l(qd, a1, Vec.qvec_scale(qd, RM.mat_vec(A, a2))),
    B.Q.eq_trans(B.Q.mul(qd, Vec.qdot(a1, Vec.qvec_scale(qd, RM.mat_vec(A, a2)))), B.Q.mul(qd, B.Q.mul(qd, Vec.qdot(a1, RM.mat_vec(A, a2)))), B.Q.mul(B.Q.mul(qd, qd), Vec.qdot(a1, RM.mat_vec(A, a2))),
      B.Q.mul_congr_r(qd, Vec.qdot(a1, Vec.qvec_scale(qd, RM.mat_vec(A, a2))), B.Q.mul(qd, Vec.qdot(a1, RM.mat_vec(A, a2))), Vec.qdot_scale_r(qd, a1, RM.mat_vec(A, a2))), B.Q.eq_sym(B.Q.mul(B.Q.mul(qd, qd), Vec.qdot(a1, RM.mat_vec(A, a2))), B.Q.mul(qd, B.Q.mul(qd, Vec.qdot(a1, RM.mat_vec(A, a2)))), B.Q.mul_assoc(qd, qd, Vec.qdot(a1, RM.mat_vec(A, a2))))),
    B.Q.mul_congr(B.Q.mul(qd, qd), N.q_of_nat(N.nat_mul(d, d)), Vec.qdot(a1, RM.mat_vec(A, a2)), Vec.qdot(a1, RM.mat_vec(A, a2)), B.Q.eq_sym(N.q_of_nat(N.nat_mul(d, d)), B.Q.mul(qd, qd), N.q_of_nat_mul(d, d)), B.Q.eq_refl(Vec.qdot(a1, RM.mat_vec(A, a2)))))
  B.Q.eq_t3(Vec.qdot(RM.vec_lift(d, y1), RM.mat_vec(mat_kron(A, mat_swap(d)), RM.vec_lift(d, y2))), Vec.qdot(b1, RM.mat_vec(A, b2)), Vec.qdot(Vec.qvec_scale(qd, a1), Vec.qvec_scale(qd, RM.mat_vec(A, a2))), B.Q.mul(N.q_of_nat(N.nat_mul(d, d)), Vec.qdot(a1, RM.mat_vec(A, a2))), qdot_lift_kron_swap_go(k, k, d, A, y1, y2, hA, hy1, hy2), h1, h2)

def vec_block_apply_PH_lift(~H: RM.RotGraph, +n: Nat, +f: Vec.QVec(), hf: {RM.vec_len(f) == N.nat_mul(n, RM.RotGraph.n(H)) : Nat}) ->
  Vec.qvec_eq(vec_block_apply(n, N.nat_mul(N.nat_mul(RM.RotGraph.n(H), RM.RotGraph.d(H)), RM.RotGraph.d(H)), mat_kron(RM.RotGraph.A_hat(H), Mat.mat_id(RM.RotGraph.d(H))), RM.vec_lift(N.nat_mul(RM.RotGraph.d(H), RM.RotGraph.d(H)), f)),
              RM.vec_lift(RM.RotGraph.d(H), vec_block_apply(n, N.nat_mul(RM.RotGraph.n(H), RM.RotGraph.d(H)), RM.RotGraph.A_hat(H), RM.vec_lift(RM.RotGraph.d(H), f)))):
  match n hf:
    case 0n _: Unit{}
    case 1n+n1 +hf1:
      +m = RM.RotGraph.n(H); +d = RM.RotGraph.d(H); +md = N.nat_mul(m, d); +dd = N.nat_mul(d, d); +mdd = N.nat_mul(md, d); +AH = RM.RotGraph.A_hat(H); +K = mat_kron(AH, Mat.mat_id(d))
      +lf = RM.vec_lift(d, f); +hlf = N.nat_eq_t3(RM.vec_len(lf), N.nat_mul(Nat.add(m, N.nat_mul(n1, m)), d), Nat.add(md, N.nat_mul(N.nat_mul(n1, m), d)), Nat.add(md, N.nat_mul(n1, md)),
        RM.vec_lift_len_of(Nat.add(m, N.nat_mul(n1, m)), d, f, hf1), N.nat_mul_add_r(m, N.nat_mul(n1, m), d), Equal.cong(Nat, Nat, s => Nat.add(md, s), N.nat_mul(N.nat_mul(n1, m), d), N.nat_mul(n1, md), N.nat_mul_assoc(n1, m, d)))
      +f0 = RM.vec_take(m, f); +fr = RM.vec_drop(m, f); +hf0 = RM.vec_take_len(m, N.nat_mul(n1, m), f, hf1); +hfr = RM.vec_drop_len(m, N.nat_mul(n1, m), f, hf1)
      +htk_l = vec_take_lift(m, N.nat_mul(n1, m), d, f, hf1); +hdr_l = vec_drop_lift(m, N.nat_mul(n1, m), d, f, hf1)
      +htk_ll = Equal.trans(Vec.QVec(), RM.vec_take(mdd, RM.vec_lift(dd, f)), RM.vec_take(mdd, RM.vec_lift(d, lf)), RM.vec_lift(d, RM.vec_take(md, lf)), Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_take(mdd, s), RM.vec_lift(dd, f), RM.vec_lift(d, lf), vec_lift_mul(d, d, f)), vec_take_lift(md, N.nat_mul(n1, md), d, lf, hlf))
      +hdr_ll = Equal.trans(Vec.QVec(), RM.vec_drop(mdd, RM.vec_lift(dd, f)), RM.vec_drop(mdd, RM.vec_lift(d, lf)), RM.vec_lift(dd, fr), Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_drop(mdd, s), RM.vec_lift(dd, f), RM.vec_lift(d, lf), vec_lift_mul(d, d, f)),
        Equal.trans(Vec.QVec(), RM.vec_drop(mdd, RM.vec_lift(d, lf)), RM.vec_lift(d, RM.vec_drop(md, lf)), RM.vec_lift(dd, fr), vec_drop_lift(md, N.nat_mul(n1, md), d, lf, hlf),
          Equal.trans(Vec.QVec(), RM.vec_lift(d, RM.vec_drop(md, lf)), RM.vec_lift(d, RM.vec_lift(d, fr)), RM.vec_lift(dd, fr), Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_lift(d, s), RM.vec_drop(md, lf), RM.vec_lift(d, fr), hdr_l), Equal.sym(Vec.QVec(), RM.vec_lift(dd, fr), RM.vec_lift(d, RM.vec_lift(d, fr)), vec_lift_mul(d, d, fr)))))
      +hh = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.mat_vec(K, t), RM.vec_lift(d, RM.mat_vec(AH, RM.vec_take(md, lf)))), RM.vec_lift(d, RM.vec_take(md, lf)), RM.vec_take(mdd, RM.vec_lift(dd, f)), Equal.sym(Vec.QVec(), RM.vec_take(mdd, RM.vec_lift(dd, f)), RM.vec_lift(d, RM.vec_take(md, lf)), htk_ll),
        mat_vec_kron_id_r_lift(md, d, AH, RM.RotGraph.hA_shape(H), RM.vec_take(md, lf), RM.vec_take_len(md, N.nat_mul(n1, md), lf, hlf)))
      +ht = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(vec_block_apply(n1, mdd, K, RM.vec_drop(mdd, RM.vec_lift(dd, f))), RM.vec_lift(d, vec_block_apply(n1, md, AH, t))), RM.vec_lift(d, fr), RM.vec_drop(md, lf), Equal.sym(Vec.QVec(), RM.vec_drop(md, lf), RM.vec_lift(d, fr), hdr_l),
        B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(vec_block_apply(n1, mdd, K, t), RM.vec_lift(d, vec_block_apply(n1, md, AH, RM.vec_lift(d, fr)))), RM.vec_lift(dd, fr), RM.vec_drop(mdd, RM.vec_lift(dd, f)), Equal.sym(Vec.QVec(), RM.vec_drop(mdd, RM.vec_lift(dd, f)), RM.vec_lift(dd, fr), hdr_ll), vec_block_apply_PH_lift(~H, n1, fr, hfr)))
      Vec.qvec_eq_trans(Vec.list_append(B.Q, RM.mat_vec(K, RM.vec_take(mdd, RM.vec_lift(dd, f))), vec_block_apply(n1, mdd, K, RM.vec_drop(mdd, RM.vec_lift(dd, f)))),
        Vec.list_append(B.Q, RM.vec_lift(d, RM.mat_vec(AH, RM.vec_take(md, lf))), RM.vec_lift(d, vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))), RM.vec_lift(d, Vec.list_append(B.Q, RM.mat_vec(AH, RM.vec_take(md, lf)), vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))),
        qvec_eq_append(RM.mat_vec(K, RM.vec_take(mdd, RM.vec_lift(dd, f))), RM.vec_lift(d, RM.mat_vec(AH, RM.vec_take(md, lf))), vec_block_apply(n1, mdd, K, RM.vec_drop(mdd, RM.vec_lift(dd, f))), RM.vec_lift(d, vec_block_apply(n1, md, AH, RM.vec_drop(md, lf))), hh, ht),
        Vec.qvec_eq_of_eq(Vec.list_append(B.Q, RM.vec_lift(d, RM.mat_vec(AH, RM.vec_take(md, lf))), RM.vec_lift(d, vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))), RM.vec_lift(d, Vec.list_append(B.Q, RM.mat_vec(AH, RM.vec_take(md, lf)), vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))),
          Equal.sym(Vec.QVec(), RM.vec_lift(d, Vec.list_append(B.Q, RM.mat_vec(AH, RM.vec_take(md, lf)), vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))), Vec.list_append(B.Q, RM.vec_lift(d, RM.mat_vec(AH, RM.vec_take(md, lf))), RM.vec_lift(d, vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))), vec_lift_append(d, RM.mat_vec(AH, RM.vec_take(md, lf)), vec_block_apply(n1, md, AH, RM.vec_drop(md, lf))))))

def vec_avg_block_apply_H(~H: RM.RotGraph, +n: Nat, +f: Vec.QVec(), hf: {RM.vec_len(f) == N.nat_mul(n, RM.RotGraph.n(H)) : Nat}) ->
  Vec.qvec_eq(RM.vec_avg(N.nat_mul(n, RM.RotGraph.n(H)), RM.RotGraph.d(H), vec_block_apply(n, N.nat_mul(RM.RotGraph.n(H), RM.RotGraph.d(H)), RM.RotGraph.A_hat(H), RM.vec_lift(RM.RotGraph.d(H), f))), vec_block_apply(n, RM.RotGraph.n(H), RM.RotGraph.W(H), f)):
  match n hf:
    case 0n _: Unit{}
    case 1n+n1 +hf1:
      +m = RM.RotGraph.n(H); +d = RM.RotGraph.d(H); +md = N.nat_mul(m, d); +AH = RM.RotGraph.A_hat(H); +WH = RM.RotGraph.W(H)
      +f0 = RM.vec_take(m, f); +fr = RM.vec_drop(m, f); +lf = RM.vec_lift(d, f)
      +v0 = RM.mat_vec(AH, RM.vec_take(md, lf)); +vr = vec_block_apply(n1, md, AH, RM.vec_drop(md, lf))
      +hh = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.vec_avg(m, d, RM.mat_vec(AH, t)), RM.mat_vec(WH, f0)), RM.vec_lift(d, f0), RM.vec_take(md, lf), Equal.sym(Vec.QVec(), RM.vec_take(md, lf), RM.vec_lift(d, f0), vec_take_lift(m, N.nat_mul(n1, m), d, f, hf1)),
        Vec.qvec_eq_sym(RM.mat_vec(WH, f0), RM.vec_avg(m, d, RM.mat_vec(AH, RM.vec_lift(d, f0))), RM.RotGraph.hW_def(H, f0, RM.vec_take_len(m, N.nat_mul(n1, m), f, hf1))))
      +ht = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.vec_avg(N.nat_mul(n1, m), d, vec_block_apply(n1, md, AH, t)), vec_block_apply(n1, m, WH, fr)), RM.vec_lift(d, fr), RM.vec_drop(md, lf), Equal.sym(Vec.QVec(), RM.vec_drop(md, lf), RM.vec_lift(d, fr), vec_drop_lift(m, N.nat_mul(n1, m), d, f, hf1)),
        vec_avg_block_apply_H(~H, n1, fr, RM.vec_drop_len(m, N.nat_mul(n1, m), f, hf1)))
      Vec.qvec_eq_trans(RM.vec_avg(Nat.add(m, N.nat_mul(n1, m)), d, Vec.list_append(B.Q, v0, vr)), Vec.list_append(B.Q, RM.vec_avg(m, d, v0), RM.vec_avg(N.nat_mul(n1, m), d, vr)), Vec.list_append(B.Q, RM.mat_vec(WH, f0), vec_block_apply(n1, m, WH, fr)),
        Vec.qvec_eq_of_eq(RM.vec_avg(Nat.add(m, N.nat_mul(n1, m)), d, Vec.list_append(B.Q, v0, vr)), Vec.list_append(B.Q, RM.vec_avg(m, d, v0), RM.vec_avg(N.nat_mul(n1, m), d, vr)), vec_avg_append(m, N.nat_mul(n1, m), d, v0, vr, RM.mat_vec_len(md, md, AH, RM.vec_take(md, lf), RM.RotGraph.hA_shape(H)))),
        qvec_eq_append(RM.vec_avg(m, d, v0), RM.mat_vec(WH, f0), RM.vec_avg(N.nat_mul(n1, m), d, vr), vec_block_apply(n1, m, WH, fr), hh, ht))

def vec_block_apply_len(+n: Nat, +r: Nat, +c: Nat, +M: Vec.QMat(), +hM: Mat.mat_shape(r, c, M), +x: Vec.QVec()) -> {RM.vec_len(vec_block_apply(n, c, M, x)) == N.nat_mul(n, r) : Nat}:
  match n:
    case 0n: {==}
    case 1n+n1: Equal.trans(Nat, RM.vec_len(Vec.list_append(B.Q, RM.mat_vec(M, RM.vec_take(c, x)), vec_block_apply(n1, c, M, RM.vec_drop(c, x)))),
      Nat.add(RM.vec_len(RM.mat_vec(M, RM.vec_take(c, x))), RM.vec_len(vec_block_apply(n1, c, M, RM.vec_drop(c, x)))), Nat.add(r, N.nat_mul(n1, r)),
      Vec.list_len_append(B.Q, RM.mat_vec(M, RM.vec_take(c, x)), vec_block_apply(n1, c, M, RM.vec_drop(c, x))),
      N.nat_add_cong(RM.vec_len(RM.mat_vec(M, RM.vec_take(c, x))), r, RM.vec_len(vec_block_apply(n1, c, M, RM.vec_drop(c, x))), N.nat_mul(n1, r), RM.mat_vec_len(r, c, M, RM.vec_take(c, x), hM), vec_block_apply_len(n1, r, c, M, hM, RM.vec_drop(c, x))))
def zz_dim_assoc(+n: Nat, +m: Nat, +d: Nat) -> {N.nat_mul(n, N.nat_mul(N.nat_mul(m, d), d)) == N.nat_mul(N.nat_mul(n, m), N.nat_mul(d, d)) : Nat}:
  Equal.trans(Nat, N.nat_mul(n, N.nat_mul(N.nat_mul(m, d), d)), N.nat_mul(n, N.nat_mul(m, N.nat_mul(d, d))), N.nat_mul(N.nat_mul(n, m), N.nat_mul(d, d)),
    Equal.cong(Nat, Nat, t => N.nat_mul(n, t), N.nat_mul(N.nat_mul(m, d), d), N.nat_mul(m, N.nat_mul(d, d)), N.nat_mul_assoc(m, d, d)),
    Equal.sym(Nat, N.nat_mul(N.nat_mul(n, m), N.nat_mul(d, d)), N.nat_mul(n, N.nat_mul(m, N.nat_mul(d, d))), N.nat_mul_assoc(n, m, N.nat_mul(d, d))))

def zz_B_tilde(+n: Nat, +WH: Vec.QMat()) -> Vec.QMat(): diag_blocks(n, WH)
def zz_W(+n: Nat, +m: Nat, +AG: Vec.QMat(), +WH: Vec.QMat()) -> Vec.QMat(): +Bt = zz_B_tilde(n, WH); +nm = N.nat_mul(n, m); Mat.mat_mul(nm, Bt, Mat.mat_mul(nm, AG, Bt))
def zz_P_H(+n: Nat, +d: Nat, +AH: Vec.QMat()) -> Vec.QMat(): diag_blocks(n, mat_kron(AH, Mat.mat_id(d)))
def zz_Q_G(+d: Nat, +AG: Vec.QMat()) -> Vec.QMat(): mat_kron(AG, mat_swap(d))
def zz_A_hat(+n: Nat, +m: Nat, +d: Nat, +AG: Vec.QMat(), +AH: Vec.QMat()) -> Vec.QMat(): +Ntot = N.nat_mul(N.nat_mul(n, m), N.nat_mul(d, d)); +PH = zz_P_H(n, d, AH); Mat.mat_mul(Ntot, PH, Mat.mat_mul(Ntot, zz_Q_G(d, AG), PH))

def zz_walk_def(~H: RM.RotGraph, +n: Nat, +AG: Vec.QMat(), +hAG: Mat.mat_shape(N.nat_mul(n, RM.RotGraph.n(H)), N.nat_mul(n, RM.RotGraph.n(H)), AG),
  +hK: Mat.mat_shape(N.nat_mul(N.nat_mul(RM.RotGraph.n(H), RM.RotGraph.d(H)), RM.RotGraph.d(H)), N.nat_mul(N.nat_mul(RM.RotGraph.n(H), RM.RotGraph.d(H)), RM.RotGraph.d(H)), mat_kron(RM.RotGraph.A_hat(H), Mat.mat_id(RM.RotGraph.d(H)))),
  +hPH: Mat.mat_shape(N.nat_mul(N.nat_mul(n, RM.RotGraph.n(H)), N.nat_mul(RM.RotGraph.d(H), RM.RotGraph.d(H))), N.nat_mul(N.nat_mul(n, RM.RotGraph.n(H)), N.nat_mul(RM.RotGraph.d(H), RM.RotGraph.d(H))), zz_P_H(n, RM.RotGraph.d(H), RM.RotGraph.A_hat(H))),
  +hPHs: Mat.mat_eq(Mat.mat_transpose(N.nat_mul(N.nat_mul(n, RM.RotGraph.n(H)), N.nat_mul(RM.RotGraph.d(H), RM.RotGraph.d(H))), zz_P_H(n, RM.RotGraph.d(H), RM.RotGraph.A_hat(H))), zz_P_H(n, RM.RotGraph.d(H), RM.RotGraph.A_hat(H))),
  +hQG: Mat.mat_shape(N.nat_mul(N.nat_mul(n, RM.RotGraph.n(H)), N.nat_mul(RM.RotGraph.d(H), RM.RotGraph.d(H))), N.nat_mul(N.nat_mul(n, RM.RotGraph.n(H)), N.nat_mul(RM.RotGraph.d(H), RM.RotGraph.d(H))), zz_Q_G(RM.RotGraph.d(H), AG)),
  +hBt: Mat.mat_shape(N.nat_mul(n, RM.RotGraph.n(H)), N.nat_mul(n, RM.RotGraph.n(H)), zz_B_tilde(n, RM.RotGraph.W(H))),
  +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(n, RM.RotGraph.n(H)) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(zz_W(n, RM.RotGraph.n(H), AG, RM.RotGraph.W(H)), f),
              RM.vec_avg(N.nat_mul(n, RM.RotGraph.n(H)), N.nat_mul(RM.RotGraph.d(H), RM.RotGraph.d(H)), RM.mat_vec(zz_A_hat(n, RM.RotGraph.n(H), RM.RotGraph.d(H), AG, RM.RotGraph.A_hat(H)), RM.vec_lift(N.nat_mul(RM.RotGraph.d(H), RM.RotGraph.d(H)), f)))):
  +m = RM.RotGraph.n(H); +d = RM.RotGraph.d(H); +hd = RM.RotGraph.hd(H); +nm = N.nat_mul(n, m); +md = N.nat_mul(m, d); +dd = N.nat_mul(d, d); +mdd = N.nat_mul(md, d); +Ntot = N.nat_mul(nm, dd)
  +AH = RM.RotGraph.A_hat(H); +hAH = RM.RotGraph.hA_shape(H); +WH = RM.RotGraph.W(H); +hWH = RM.RotGraph.hW_shape(H); +Bt = zz_B_tilde(n, WH); +K = mat_kron(AH, Mat.mat_id(d)); +PH = zz_P_H(n, d, AH); +QG = zz_Q_G(d, AG)
  +Wzz = zz_W(n, m, AG, WH); +hWzz = Mat.mat_shape_mul(nm, nm, nm, Bt, Mat.mat_mul(nm, AG, Bt), hBt, Mat.mat_shape_mul(nm, nm, nm, AG, Bt, hAG, hBt))
  +Azz = zz_A_hat(n, m, d, AG, AH); +hAzz = Mat.mat_shape_mul(Ntot, Ntot, Ntot, PH, Mat.mat_mul(Ntot, QG, PH), hPH, Mat.mat_shape_mul(Ntot, Ntot, Ntot, QG, PH, hQG, hPH))
  +u = RM.mat_vec(Wzz, f); +v = RM.vec_avg(nm, dd, RM.mat_vec(Azz, RM.vec_lift(dd, f))); +hu = RM.mat_vec_len(nm, nm, Wzz, f, hWzz)
  +hl = Equal.trans(Nat, RM.vec_len(u), nm, RM.vec_len(v), hu, Equal.sym(Nat, RM.vec_len(v), nm, RM.vec_avg_len(nm, dd, RM.mat_vec(Azz, RM.vec_lift(dd, f)))))
  +g = Vec.qvec_sub(u, v); +hg = Equal.trans(Nat, RM.vec_len(g), RM.vec_len(u), nm, Vec.qvec_sub_len(u, v, hl), hu); +eass = zz_dim_assoc(n, m, d)
  +yf = vec_block_apply(n, md, AH, RM.vec_lift(d, f)); +yg = vec_block_apply(n, md, AH, RM.vec_lift(d, g))
  +hyf = Equal.trans(Nat, RM.vec_len(yf), N.nat_mul(n, md), N.nat_mul(nm, d), vec_block_apply_len(n, md, md, AH, hAH, RM.vec_lift(d, f)), Equal.sym(Nat, N.nat_mul(nm, d), N.nat_mul(n, md), N.nat_mul_assoc(n, m, d)))
  +hyg = Equal.trans(Nat, RM.vec_len(yg), N.nat_mul(n, md), N.nat_mul(nm, d), vec_block_apply_len(n, md, md, AH, hAH, RM.vec_lift(d, g)), Equal.sym(Nat, N.nat_mul(nm, d), N.nat_mul(n, md), N.nat_mul_assoc(n, m, d)))
  +hPHf = Vec.qvec_eq_trans(RM.mat_vec(PH, RM.vec_lift(dd, f)), vec_block_apply(n, mdd, K, RM.vec_lift(dd, f)), RM.vec_lift(d, yf),
    mat_vec_diag_blocks(n, mdd, mdd, K, hK, RM.vec_lift(dd, f), Equal.trans(Nat, RM.vec_len(RM.vec_lift(dd, f)), Ntot, N.nat_mul(n, mdd), RM.vec_lift_len_of(nm, dd, f, hf), Equal.sym(Nat, N.nat_mul(n, mdd), Ntot, eass))), vec_block_apply_PH_lift(~H, n, f, hf))
  +hPHg = Vec.qvec_eq_trans(RM.mat_vec(PH, RM.vec_lift(dd, g)), vec_block_apply(n, mdd, K, RM.vec_lift(dd, g)), RM.vec_lift(d, yg),
    mat_vec_diag_blocks(n, mdd, mdd, K, hK, RM.vec_lift(dd, g), Equal.trans(Nat, RM.vec_len(RM.vec_lift(dd, g)), Ntot, N.nat_mul(n, mdd), RM.vec_lift_len_of(nm, dd, g, hg), Equal.sym(Nat, N.nat_mul(n, mdd), Ntot, eass))), vec_block_apply_PH_lift(~H, n, g, hg))
  +havg_f = Vec.qvec_eq_trans(RM.vec_avg(nm, d, yf), vec_block_apply(n, m, WH, f), RM.mat_vec(Bt, f), vec_avg_block_apply_H(~H, n, f, hf), Vec.qvec_eq_sym(RM.mat_vec(Bt, f), vec_block_apply(n, m, WH, f), mat_vec_diag_blocks(n, m, m, WH, hWH, f, hf)))
  +havg_g = Vec.qvec_eq_trans(RM.vec_avg(nm, d, yg), vec_block_apply(n, m, WH, g), RM.mat_vec(Bt, g), vec_avg_block_apply_H(~H, n, g, hg), Vec.qvec_eq_sym(RM.mat_vec(Bt, g), vec_block_apply(n, m, WH, g), mat_vec_diag_blocks(n, m, m, WH, hWH, g, hg)))
  +hL = B.Q.mul_congr_r(N.q_of_nat(dd), Vec.qdot(g, u), Vec.qdot(RM.mat_vec(Bt, g), RM.mat_vec(AG, RM.mat_vec(Bt, f))),
    B.Q.eq_trans(Vec.qdot(g, u), Vec.qdot(g, RM.mat_vec(Bt, RM.mat_vec(AG, RM.mat_vec(Bt, f)))), Vec.qdot(RM.mat_vec(Bt, g), RM.mat_vec(AG, RM.mat_vec(Bt, f))),
      Vec.qdot_congr(g, g, u, RM.mat_vec(Bt, RM.mat_vec(AG, RM.mat_vec(Bt, f))), Vec.qvec_eq_refl(g), sandwich_act(nm, Bt, AG, hBt, hAG, f, hf)),
      mat_self_adjoint_of_sym(nm, Bt, hBt, mat_kron_sym(n, m, Mat.mat_id(n), WH, Mat.mat_shape_id(n), hWH, mat_transpose_id(n), RM.rot_W_sym(~H)), g, RM.mat_vec(AG, RM.mat_vec(Bt, f)), hg, RM.mat_vec_len(nm, nm, AG, RM.mat_vec(Bt, f), hAG))))
  +hM = B.Q.eq_trans(B.Q.mul(N.q_of_nat(dd), Vec.qdot(RM.mat_vec(Bt, g), RM.mat_vec(AG, RM.mat_vec(Bt, f)))), B.Q.mul(N.q_of_nat(dd), Vec.qdot(RM.vec_avg(nm, d, yg), RM.mat_vec(AG, RM.vec_avg(nm, d, yf)))), Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(QG, RM.vec_lift(d, yf))),
    B.Q.mul_congr_r(N.q_of_nat(dd), Vec.qdot(RM.mat_vec(Bt, g), RM.mat_vec(AG, RM.mat_vec(Bt, f))), Vec.qdot(RM.vec_avg(nm, d, yg), RM.mat_vec(AG, RM.vec_avg(nm, d, yf))),
      Vec.qdot_congr(RM.mat_vec(Bt, g), RM.vec_avg(nm, d, yg), RM.mat_vec(AG, RM.mat_vec(Bt, f)), RM.mat_vec(AG, RM.vec_avg(nm, d, yf)), Vec.qvec_eq_sym(RM.vec_avg(nm, d, yg), RM.mat_vec(Bt, g), havg_g),
        RM.mat_vec_congr(AG, AG, RM.mat_vec(Bt, f), RM.vec_avg(nm, d, yf), Mat.mat_eq_refl(AG), Vec.qvec_eq_sym(RM.vec_avg(nm, d, yf), RM.mat_vec(Bt, f), havg_f)))),
    B.Q.eq_sym(Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(QG, RM.vec_lift(d, yf))), B.Q.mul(N.q_of_nat(dd), Vec.qdot(RM.vec_avg(nm, d, yg), RM.mat_vec(AG, RM.vec_avg(nm, d, yf)))), qdot_lift_kron_swap(nm, d, hd, AG, hAG, yg, yf, hyg, hyf)))
  +hR = B.Q.eq_t3(Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(QG, RM.vec_lift(d, yf))), Vec.qdot(RM.mat_vec(PH, RM.vec_lift(dd, g)), RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f)))),
    Vec.qdot(RM.vec_lift(dd, g), RM.mat_vec(Azz, RM.vec_lift(dd, f))), B.Q.mul(N.q_of_nat(dd), Vec.qdot(g, v)),
    Vec.qdot_congr(RM.vec_lift(d, yg), RM.mat_vec(PH, RM.vec_lift(dd, g)), RM.mat_vec(QG, RM.vec_lift(d, yf)), RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f))),
      Vec.qvec_eq_sym(RM.mat_vec(PH, RM.vec_lift(dd, g)), RM.vec_lift(d, yg), hPHg), RM.mat_vec_congr(QG, QG, RM.vec_lift(d, yf), RM.mat_vec(PH, RM.vec_lift(dd, f)), Mat.mat_eq_refl(QG), Vec.qvec_eq_sym(RM.mat_vec(PH, RM.vec_lift(dd, f)), RM.vec_lift(d, yf), hPHf))),
    B.Q.eq_trans(Vec.qdot(RM.mat_vec(PH, RM.vec_lift(dd, g)), RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f)))), Vec.qdot(RM.vec_lift(dd, g), RM.mat_vec(PH, RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f))))), Vec.qdot(RM.vec_lift(dd, g), RM.mat_vec(Azz, RM.vec_lift(dd, f))),
      B.Q.eq_sym(Vec.qdot(RM.vec_lift(dd, g), RM.mat_vec(PH, RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f))))), Vec.qdot(RM.mat_vec(PH, RM.vec_lift(dd, g)), RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f)))),
        mat_self_adjoint_of_sym(Ntot, PH, hPH, hPHs, RM.vec_lift(dd, g), RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f))), RM.vec_lift_len_of(nm, dd, g, hg), RM.mat_vec_len(Ntot, Ntot, QG, RM.mat_vec(PH, RM.vec_lift(dd, f)), hQG))),
      Vec.qdot_congr(RM.vec_lift(dd, g), RM.vec_lift(dd, g), RM.mat_vec(PH, RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f)))), RM.mat_vec(Azz, RM.vec_lift(dd, f)), Vec.qvec_eq_refl(RM.vec_lift(dd, g)),
        Vec.qvec_eq_sym(RM.mat_vec(Azz, RM.vec_lift(dd, f)), RM.mat_vec(PH, RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f)))), sandwich_act(Ntot, PH, QG, hPH, hQG, RM.vec_lift(dd, f), RM.vec_lift_len_of(nm, dd, f, hf))))),
    RM.qdot_lift_eq_d_qdot_avg(nm, dd, g, RM.mat_vec(Azz, RM.vec_lift(dd, f)), N.nat_mul_ge1(d, d, hd, hd), hg, RM.mat_vec_len(Ntot, Ntot, Azz, RM.vec_lift(dd, f), hAzz)))
  qvec_eq_of_qdot(u, v, hl, RM.q_mul_pos_cancel_eq(N.q_of_nat(dd), Vec.qdot(g, u), Vec.qdot(g, v), N.q_of_nat_pos(dd, N.nat_mul_ge1(d, d, hd, hd)),
    B.Q.eq_t3(B.Q.mul(N.q_of_nat(dd), Vec.qdot(g, u)), B.Q.mul(N.q_of_nat(dd), Vec.qdot(RM.mat_vec(Bt, g), RM.mat_vec(AG, RM.mat_vec(Bt, f)))), Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(QG, RM.vec_lift(d, yf))), B.Q.mul(N.q_of_nat(dd), Vec.qdot(g, v)), hL, hM, hR)))

def rot_zigzag_step(~H: RM.RotGraph, G: RM.RotGraph, +hdim: {RM.RotGraph.d(G) == RM.RotGraph.n(H) : Nat}) -> RM.RotGraph:
  match G hdim:
    case RM.MkRotGraph{+n, +dG, +hn, _, +AG, +hAG_sh, +hAG_sym, +hAG_inv, +hAG_1, _, _, _} +hd0:
      +m = RM.RotGraph.n(H); +d = RM.RotGraph.d(H); +hm = RM.RotGraph.hn(H); +hd = RM.RotGraph.hd(H)
      +nm = N.nat_mul(n, m); +md = N.nat_mul(m, d); +dd = N.nat_mul(d, d); +mdd = N.nat_mul(md, d); +Ntot = N.nat_mul(nm, dd)
      +eG = Equal.cong(Nat, Nat, t => N.nat_mul(n, t), dG, m, hd0); +eass = zz_dim_assoc(n, m, d)
      +hAG = B.Eq.subst(Nat, t => Mat.mat_shape(t, t, AG), N.nat_mul(n, dG), nm, eG, hAG_sh)
      +hAGs = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, AG), AG), N.nat_mul(n, dG), nm, eG, hAG_sym)
      +hAGi = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_mul(t, AG, AG), Mat.mat_id(t)), N.nat_mul(n, dG), nm, eG, hAG_inv)
      +hAG1 = B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(AG, RM.vec_ones(t)), RM.vec_ones(t)), N.nat_mul(n, dG), nm, eG, hAG_1)
      +AH = RM.RotGraph.A_hat(H); +hAH = RM.RotGraph.hA_shape(H); +WH = RM.RotGraph.W(H); +hWH = RM.RotGraph.hW_shape(H)
      +K = mat_kron(AH, Mat.mat_id(d)); +hK = mat_kron_shape(md, md, d, d, AH, Mat.mat_id(d), hAH, Mat.mat_shape_id(d))
      +hKs = mat_kron_sym(md, d, AH, Mat.mat_id(d), hAH, Mat.mat_shape_id(d), RM.RotGraph.hA_sym(H), mat_transpose_id(d))
      +hKi = mat_kron_inv(md, d, AH, Mat.mat_id(d), hAH, Mat.mat_shape_id(d), RM.RotGraph.hA_inv(H), RM.mat_mul_id_l(d, d, Mat.mat_id(d), Mat.mat_shape_id(d)))
      +hK1 = mat_kron_ones(md, d, AH, Mat.mat_id(d), hAH, Mat.mat_shape_id(d), RM.RotGraph.hA_ones(H), RM.mat_vec_id(d, RM.vec_ones(d), RM.vec_ones_len(d)))
      +PH = zz_P_H(n, d, AH); +QG = zz_Q_G(d, AG); +Azz = zz_A_hat(n, m, d, AG, AH); +Bt = zz_B_tilde(n, WH); +Wzz = zz_W(n, m, AG, WH)
      +hPH = B.Eq.subst(Nat, t => Mat.mat_shape(t, t, PH), N.nat_mul(n, mdd), Ntot, eass, mat_kron_shape(n, n, mdd, mdd, Mat.mat_id(n), K, Mat.mat_shape_id(n), hK))
      +hPHs = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, PH), PH), N.nat_mul(n, mdd), Ntot, eass, mat_kron_sym(n, mdd, Mat.mat_id(n), K, Mat.mat_shape_id(n), hK, mat_transpose_id(n), hKs))
      +hPHi = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_mul(t, PH, PH), Mat.mat_id(t)), N.nat_mul(n, mdd), Ntot, eass, mat_kron_inv(n, mdd, Mat.mat_id(n), K, Mat.mat_shape_id(n), hK, RM.mat_mul_id_l(n, n, Mat.mat_id(n), Mat.mat_shape_id(n)), hKi))
      +hPH1 = B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(PH, RM.vec_ones(t)), RM.vec_ones(t)), N.nat_mul(n, mdd), Ntot, eass, mat_kron_ones(n, mdd, Mat.mat_id(n), K, Mat.mat_shape_id(n), hK, RM.mat_vec_id(n, RM.vec_ones(n), RM.vec_ones_len(n)), hK1))
      +hQG = mat_kron_shape(nm, nm, dd, dd, AG, mat_swap(d), hAG, mat_swap_shape(d))
      +hQGs = mat_kron_sym(nm, dd, AG, mat_swap(d), hAG, mat_swap_shape(d), hAGs, mat_swap_sym(d))
      +hQGi = mat_kron_inv(nm, dd, AG, mat_swap(d), hAG, mat_swap_shape(d), hAGi, mat_swap_inv(d))
      +hQG1 = mat_kron_ones(nm, dd, AG, mat_swap(d), hAG, mat_swap_shape(d), hAG1, mat_swap_ones(d))
      +hQP = Mat.mat_shape_mul(Ntot, Ntot, Ntot, QG, PH, hQG, hPH); +o = RM.vec_ones(Ntot)
      +hAzz1 = Vec.qvec_eq_t3(RM.mat_vec(Azz, o), RM.mat_vec(PH, RM.mat_vec(QG, RM.mat_vec(PH, o))), RM.mat_vec(PH, o), o, sandwich_act(Ntot, PH, QG, hPH, hQG, o, RM.vec_ones_len(Ntot)),
        RM.mat_vec_congr(PH, PH, RM.mat_vec(QG, RM.mat_vec(PH, o)), o, Mat.mat_eq_refl(PH), Vec.qvec_eq_trans(RM.mat_vec(QG, RM.mat_vec(PH, o)), RM.mat_vec(QG, o), o, RM.mat_vec_congr(QG, QG, RM.mat_vec(PH, o), o, Mat.mat_eq_refl(QG), hPH1), hQG1)), hPH1)
      +hBt = mat_kron_shape(n, n, m, m, Mat.mat_id(n), WH, Mat.mat_shape_id(n), hWH)
      RM.MkRotGraph{nm, dd, N.nat_mul_ge1(n, m, hn, hm), N.nat_mul_ge1(d, d, hd, hd), Azz,
        Mat.mat_shape_mul(Ntot, Ntot, Ntot, PH, Mat.mat_mul(Ntot, QG, PH), hPH, hQP), sandwich_sym(Ntot, PH, QG, hPH, hQG, hPHs, hQGs), sandwich_inv(Ntot, PH, QG, hPH, hQG, hPHi, hQGi), hAzz1,
        Wzz, Mat.mat_shape_mul(nm, nm, nm, Bt, Mat.mat_mul(nm, AG, Bt), hBt, Mat.mat_shape_mul(nm, nm, nm, AG, Bt, hAG, hBt)), +f => hf => zz_walk_def(~H, n, AG, hAG, hK, hPH, hPHs, hQG, hBt, f, hf)}

def rot_zigzag(~G: RM.RotGraph, ~H: RM.RotGraph, +hdim: {RM.RotGraph.d(G) == RM.RotGraph.n(H) : Nat}) -> RM.RotGraph: rot_zigzag_step(~H, G, hdim)
def rot_zigzag_step_n(~H: RM.RotGraph, G: RM.RotGraph, +hdim: {RM.RotGraph.d(G) == RM.RotGraph.n(H) : Nat}) -> {RM.RotGraph.n(rot_zigzag_step(~H, G, hdim)) == N.nat_mul(RM.RotGraph.n(G), RM.RotGraph.n(H)) : Nat}:
  match G hdim:
    case RM.MkRotGraph{_, _, _, _, _, _, _, _, _, _, _, _} _: {==}
def rot_zigzag_step_d(~H: RM.RotGraph, G: RM.RotGraph, +hdim: {RM.RotGraph.d(G) == RM.RotGraph.n(H) : Nat}) -> {RM.RotGraph.d(rot_zigzag_step(~H, G, hdim)) == N.nat_mul(RM.RotGraph.d(H), RM.RotGraph.d(H)) : Nat}:
  match G hdim:
    case RM.MkRotGraph{_, _, _, _, _, _, _, _, _, _, _, _} _: {==}

# --- 4. Pure-Rational Zig-Zag Spectral Bound: `s(G (z) H) <= 2 * (sG + sH)` ---

def qvec_sub_append(+u1: Vec.QVec(), +u2: Vec.QVec(), +v1: Vec.QVec(), +v2: Vec.QVec(), hl: {RM.vec_len(u1) == RM.vec_len(v1) : Nat}) ->
  {Vec.qvec_sub(Vec.list_append(B.Q, u1, u2), Vec.list_append(B.Q, v1, v2)) == Vec.list_append(B.Q, Vec.qvec_sub(u1, v1), Vec.qvec_sub(u2, v2)) : Vec.QVec()}:
  match u1 v1 hl:
    case Nil{} Nil{} _: {==}
    case Nil{} Con{_, ys} h0: B.Empty.elim({Vec.qvec_sub(u2, Vec.list_append(B.Q, v1, v2)) == Vec.qvec_sub(u2, v2) : Vec.QVec()}, N.nat_zero_ne_succ(RM.vec_len(ys), h0))
    case Con{_, xs} Nil{} h0: B.Empty.elim({Vec.qvec_sub(Vec.list_append(B.Q, u1, u2), v2) == Vec.qvec_sub(u2, v2) : Vec.QVec()}, N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case Con{+x, +xs} Con{+y, +ys} h1: Equal.cong(Vec.QVec(), Vec.QVec(), s => Con{B.Q.sub(x, y), s}, Vec.qvec_sub(Vec.list_append(B.Q, xs, u2), Vec.list_append(B.Q, ys, v2)), Vec.list_append(B.Q, Vec.qvec_sub(xs, ys), Vec.qvec_sub(u2, v2)), qvec_sub_append(xs, u2, ys, v2, N.nat_succ_inj(RM.vec_len(xs), RM.vec_len(ys), h1)))

def cloud_perp_block0_orth(+m: Nat, +hm: N.NatLe(1n, m), +z0: Vec.QVec(), +hz0: {RM.vec_len(z0) == m : Nat}) -> RM.orth_const(Vec.qvec_sub(z0, RM.vec_const(m, B.Q.mul(N.q_inv_nat(m), RM.vec_sum(z0))))):
  +c = B.Q.mul(N.q_inv_nat(m), RM.vec_sum(z0)); +cm = RM.vec_const(m, c)
  +hsub = RM.vec_sum_sub(z0, cm, Equal.trans(Nat, RM.vec_len(z0), m, RM.vec_len(cm), hz0, Equal.sym(Nat, RM.vec_len(cm), m, RM.vec_const_len(m, c))))
  R.Ring.q_eq_ideal({Con{RM.vec_sum(Vec.qvec_sub(z0, cm)), Con{RM.vec_sum(z0), Con{RM.vec_sum(cm), Con{N.q_of_nat(m), Con{N.q_inv_nat(m), Nil{}}}}}} : R.QEnv()}, R.QV{0}, R.QC{B.Q.zero()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QSub{R.QV{1}, R.QV{2}}, hsub},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{2}, R.QMul{R.QV{3}, R.QMul{R.QV{4}, R.QV{1}}}, RM.vec_sum_const(m, c)},
    Con{R.EqHyp{R.QNeg{R.QV{1}}, R.QMul{R.QV{3}, R.QV{4}}, R.QC{B.Q.one()}, N.q_of_nat_mul_inv(m, hm)}, Nil{}}}}, {==})

def vec_block_apply_contraction(~H: RM.RotGraph, +n: Nat, +x: Vec.QVec(), hx: {RM.vec_len(x) == N.nat_mul(n, RM.RotGraph.n(H)) : Nat}) -> B.Q.le(RM.norm_sq(vec_block_apply(n, RM.RotGraph.n(H), RM.RotGraph.W(H), x)), RM.norm_sq(x)):
  match n hx:
    case 0n hx0:
      match x hx0:
        case Nil{} _: B.Q.le_refl(B.Q.zero())
        case Con{_, xs} h0: B.Empty.elim(B.Q.le(B.Q.zero(), RM.norm_sq(x)), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+n1 +hx1:
      +m = RM.RotGraph.n(H); +W = RM.RotGraph.W(H); +x0 = RM.vec_take(m, x); +xr = RM.vec_drop(m, x); +Wx0 = RM.mat_vec(W, x0); +br = vec_block_apply(n1, m, W, xr)
      +hR = B.Q.eq_trans(B.Q.add(RM.norm_sq(x0), RM.norm_sq(xr)), RM.norm_sq(Vec.list_append(B.Q, x0, xr)), RM.norm_sq(x),
        B.Q.eq_sym(RM.norm_sq(Vec.list_append(B.Q, x0, xr)), B.Q.add(RM.norm_sq(x0), RM.norm_sq(xr)), Vec.qdot_append(x0, xr, x0, xr, {==})), RM.norm_sq_congr(Vec.list_append(B.Q, x0, xr), x, Vec.qvec_eq_of_eq(Vec.list_append(B.Q, x0, xr), x, RM.vec_take_drop_append(m, x))))
      B.Q.le_rw(B.Q.add(RM.norm_sq(Wx0), RM.norm_sq(br)), RM.norm_sq(Vec.list_append(B.Q, Wx0, br)), B.Q.add(RM.norm_sq(x0), RM.norm_sq(xr)), RM.norm_sq(x),
        B.Q.eq_sym(RM.norm_sq(Vec.list_append(B.Q, Wx0, br)), B.Q.add(RM.norm_sq(Wx0), RM.norm_sq(br)), Vec.qdot_append(Wx0, br, Wx0, br, {==})), hR,
        B.Q.le_add_le(RM.norm_sq(Wx0), RM.norm_sq(x0), RM.norm_sq(br), RM.norm_sq(xr), RM.rot_W_contraction(~H, x0, RM.vec_take_len(m, N.nat_mul(n1, m), x, hx1)), vec_block_apply_contraction(~H, n1, xr, RM.vec_drop_len(m, N.nat_mul(n1, m), x, hx1))))
def B_tilde_contraction(~H: RM.RotGraph, +n: Nat, +x: Vec.QVec(), +hx: {RM.vec_len(x) == N.nat_mul(n, RM.RotGraph.n(H)) : Nat}) -> B.Q.le(RM.norm_sq(RM.mat_vec(zz_B_tilde(n, RM.RotGraph.W(H)), x)), RM.norm_sq(x)):
  +m = RM.RotGraph.n(H); +W = RM.RotGraph.W(H)
  B.Q.le_rw(RM.norm_sq(vec_block_apply(n, m, W, x)), RM.norm_sq(RM.mat_vec(zz_B_tilde(n, W), x)), RM.norm_sq(x), RM.norm_sq(x),
    RM.norm_sq_congr(vec_block_apply(n, m, W, x), RM.mat_vec(zz_B_tilde(n, W), x), Vec.qvec_eq_sym(RM.mat_vec(zz_B_tilde(n, W), x), vec_block_apply(n, m, W, x), mat_vec_diag_blocks(n, m, m, W, RM.RotGraph.hW_shape(H), x, hx))),
    B.Q.eq_refl(RM.norm_sq(x)), vec_block_apply_contraction(~H, n, x, hx))

def vec_block_apply_perp_bound(~H: RM.RotGraph, ~sH: B.Q, ~hH: RM.HasSpectralBound(RM.RotGraph.n(H), RM.RotGraph.W(H), sH), +n: Nat, +z: Vec.QVec(), hz: {RM.vec_len(z) == N.nat_mul(n, RM.RotGraph.n(H)) : Nat}) ->
  B.Q.le(RM.norm_sq(vec_block_apply(n, RM.RotGraph.n(H), RM.RotGraph.W(H), RM.cloud_perp(n, RM.RotGraph.n(H), z))), B.Q.mul(sH, RM.norm_sq(RM.cloud_perp(n, RM.RotGraph.n(H), z)))):
  match n hz:
    case 0n hz0:
      match z hz0:
        case Nil{} _: B.Q.le_of_eq(B.Q.zero(), B.Q.mul(sH, B.Q.zero()), B.Q.eq_sym(B.Q.mul(sH, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(sH)))
        case Con{_, xs} h0: B.Empty.elim(B.Q.le(B.Q.zero(), B.Q.mul(sH, RM.norm_sq(Vec.qvec_sub(z, Nil{})))), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+n1 +hz1:
      +m = RM.RotGraph.n(H); +hm = RM.RotGraph.hn(H); +W = RM.RotGraph.W(H); +z0 = RM.vec_take(m, z); +zr = RM.vec_drop(m, z); +hz0 = RM.vec_take_len(m, N.nat_mul(n1, m), z, hz1)
      +c0 = RM.vec_const(m, B.Q.mul(N.q_inv_nat(m), RM.vec_sum(z0))); +p0 = Vec.qvec_sub(z0, c0); +pr = RM.cloud_perp(n1, m, zr); +p = RM.cloud_perp(1n+n1, m, z)
      +hzc = Equal.trans(Nat, RM.vec_len(z0), m, RM.vec_len(c0), hz0, Equal.sym(Nat, RM.vec_len(c0), m, RM.vec_const_len(m, B.Q.mul(N.q_inv_nat(m), RM.vec_sum(z0)))))
      +hp0 = Equal.trans(Nat, RM.vec_len(p0), RM.vec_len(z0), m, Vec.qvec_sub_len(z0, c0, hzc), hz0)
      +hsplit = Equal.trans(Vec.QVec(), p, Vec.qvec_sub(Vec.list_append(B.Q, z0, zr), Vec.list_append(B.Q, c0, RM.cloud_par(n1, m, zr))), Vec.list_append(B.Q, p0, pr),
        Equal.cong(Vec.QVec(), Vec.QVec(), s => Vec.qvec_sub(s, RM.cloud_par(1n+n1, m, z)), z, Vec.list_append(B.Q, z0, zr), Equal.sym(Vec.QVec(), Vec.list_append(B.Q, z0, zr), z, RM.vec_take_drop_append(m, z))), qvec_sub_append(z0, zr, c0, RM.cloud_par(n1, m, zr), hzc))
      +Wp0 = RM.mat_vec(W, p0); +bpr = vec_block_apply(n1, m, W, pr)
      +hact = app_cong(B.Q, RM.mat_vec(W, RM.vec_take(m, p)), Wp0, vec_block_apply(n1, m, W, RM.vec_drop(m, p)), bpr,
        Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.mat_vec(W, s), RM.vec_take(m, p), p0, Equal.trans(Vec.QVec(), RM.vec_take(m, p), RM.vec_take(m, Vec.list_append(B.Q, p0, pr)), p0, Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_take(m, s), p, Vec.list_append(B.Q, p0, pr), hsplit), RM.vec_take_append(m, p0, pr, hp0))),
        Equal.cong(Vec.QVec(), Vec.QVec(), s => vec_block_apply(n1, m, W, s), RM.vec_drop(m, p), pr, Equal.trans(Vec.QVec(), RM.vec_drop(m, p), RM.vec_drop(m, Vec.list_append(B.Q, p0, pr)), pr, Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_drop(m, s), p, Vec.list_append(B.Q, p0, pr), hsplit), RM.vec_drop_append(m, p0, pr, hp0))))
      +hL = B.Q.eq_trans(B.Q.add(RM.norm_sq(Wp0), RM.norm_sq(bpr)), RM.norm_sq(Vec.list_append(B.Q, Wp0, bpr)), RM.norm_sq(vec_block_apply(1n+n1, m, W, p)),
        B.Q.eq_sym(RM.norm_sq(Vec.list_append(B.Q, Wp0, bpr)), B.Q.add(RM.norm_sq(Wp0), RM.norm_sq(bpr)), Vec.qdot_append(Wp0, bpr, Wp0, bpr, {==})),
        RM.norm_sq_congr(Vec.list_append(B.Q, Wp0, bpr), vec_block_apply(1n+n1, m, W, p), Vec.qvec_eq_of_eq(Vec.list_append(B.Q, Wp0, bpr), vec_block_apply(1n+n1, m, W, p), Equal.sym(Vec.QVec(), vec_block_apply(1n+n1, m, W, p), Vec.list_append(B.Q, Wp0, bpr), hact))))
      +hR = B.Q.eq_t3(B.Q.add(B.Q.mul(sH, RM.norm_sq(p0)), B.Q.mul(sH, RM.norm_sq(pr))), B.Q.mul(sH, B.Q.add(RM.norm_sq(p0), RM.norm_sq(pr))), B.Q.mul(sH, RM.norm_sq(Vec.list_append(B.Q, p0, pr))), B.Q.mul(sH, RM.norm_sq(p)),
        B.Q.eq_sym(B.Q.mul(sH, B.Q.add(RM.norm_sq(p0), RM.norm_sq(pr))), B.Q.add(B.Q.mul(sH, RM.norm_sq(p0)), B.Q.mul(sH, RM.norm_sq(pr))), B.Q.mul_add(sH, RM.norm_sq(p0), RM.norm_sq(pr))),
        B.Q.mul_congr_r(sH, B.Q.add(RM.norm_sq(p0), RM.norm_sq(pr)), RM.norm_sq(Vec.list_append(B.Q, p0, pr)), B.Q.eq_sym(RM.norm_sq(Vec.list_append(B.Q, p0, pr)), B.Q.add(RM.norm_sq(p0), RM.norm_sq(pr)), Vec.qdot_append(p0, pr, p0, pr, {==}))),
        B.Q.mul_congr_r(sH, RM.norm_sq(Vec.list_append(B.Q, p0, pr)), RM.norm_sq(p), RM.norm_sq_congr(Vec.list_append(B.Q, p0, pr), p, Vec.qvec_eq_of_eq(Vec.list_append(B.Q, p0, pr), p, Equal.sym(Vec.QVec(), p, Vec.list_append(B.Q, p0, pr), hsplit)))))
      B.Q.le_rw(B.Q.add(RM.norm_sq(Wp0), RM.norm_sq(bpr)), RM.norm_sq(vec_block_apply(1n+n1, m, W, p)), B.Q.add(B.Q.mul(sH, RM.norm_sq(p0)), B.Q.mul(sH, RM.norm_sq(pr))), B.Q.mul(sH, RM.norm_sq(p)),
        hL, hR, B.Q.le_add_le(RM.norm_sq(Wp0), B.Q.mul(sH, RM.norm_sq(p0)), RM.norm_sq(bpr), B.Q.mul(sH, RM.norm_sq(pr)), hH(p0, hp0, cloud_perp_block0_orth(m, hm, z0, hz0)), vec_block_apply_perp_bound(~H, ~sH, ~hH, n1, zr, RM.vec_drop_len(m, N.nat_mul(n1, m), z, hz1))))
def B_tilde_perp_bound(~H: RM.RotGraph, ~sH: B.Q, ~hH: RM.HasSpectralBound(RM.RotGraph.n(H), RM.RotGraph.W(H), sH), +n: Nat, +z: Vec.QVec(), +hz: {RM.vec_len(z) == N.nat_mul(n, RM.RotGraph.n(H)) : Nat}) ->
  B.Q.le(RM.norm_sq(RM.mat_vec(zz_B_tilde(n, RM.RotGraph.W(H)), RM.cloud_perp(n, RM.RotGraph.n(H), z))), B.Q.mul(sH, RM.norm_sq(RM.cloud_perp(n, RM.RotGraph.n(H), z)))):
  +m = RM.RotGraph.n(H); +nm = N.nat_mul(n, m); +W = RM.RotGraph.W(H); +p = RM.cloud_perp(n, m, z)
  +hp = Equal.trans(Nat, RM.vec_len(p), RM.vec_len(z), nm, Vec.qvec_sub_len(z, RM.cloud_par(n, m, z), Equal.trans(Nat, RM.vec_len(z), nm, RM.vec_len(RM.cloud_par(n, m, z)), hz, Equal.sym(Nat, RM.vec_len(RM.cloud_par(n, m, z)), nm, RM.cloud_par_len(n, m, z)))), hz)
  B.Q.le_rw(RM.norm_sq(vec_block_apply(n, m, W, p)), RM.norm_sq(RM.mat_vec(zz_B_tilde(n, W), p)), B.Q.mul(sH, RM.norm_sq(p)), B.Q.mul(sH, RM.norm_sq(p)),
    RM.norm_sq_congr(vec_block_apply(n, m, W, p), RM.mat_vec(zz_B_tilde(n, W), p), Vec.qvec_eq_sym(RM.mat_vec(zz_B_tilde(n, W), p), vec_block_apply(n, m, W, p), mat_vec_diag_blocks(n, m, m, W, RM.RotGraph.hW_shape(H), p, hp))),
    B.Q.eq_refl(B.Q.mul(sH, RM.norm_sq(p))), vec_block_apply_perp_bound(~H, ~sH, ~hH, n, z, hz))

# THE 5-LINE PURE-RATIONAL ZIG-ZAG SPECTRAL BOUND: `s(G (z) H) <= 2 * (sG + sH)`!
def zigzag_spectral_bound_step(~H: RM.RotGraph, ~sH: B.Q, ~hH: RM.HasSpectralBound(RM.RotGraph.n(H), RM.RotGraph.W(H), sH),
  G: RM.RotGraph, +hdim: {RM.RotGraph.d(G) == RM.RotGraph.n(H) : Nat}, +sG: B.Q, +hsG: B.Q.nonneg(sG), +hsH: B.Q.nonneg(sH), hG: RM.HasSpectralBound(RM.RotGraph.n(G), RM.RotGraph.W(G), sG)) ->
  RM.HasSpectralBound(N.nat_mul(RM.RotGraph.n(G), RM.RotGraph.n(H)), RM.RotGraph.W(rot_zigzag_step(~H, G, hdim)), B.Q.mul(B.Q.two(), B.Q.add(sG, sH))):
  match G hdim hG:
    case RM.MkRotGraph{+n, +dG, _, _, +AG, +hAG_sh, +hAG_sym, +hAG_inv, _, +WG, _, hWG_def} +hd0 hG0:
      +f => hf0 => horth =>
        +hf = hf0; +m = RM.RotGraph.n(H); +hm = RM.RotGraph.hn(H); +nm = N.nat_mul(n, m); +WH = RM.RotGraph.W(H); +hWH = RM.RotGraph.hW_shape(H)
        +eG = Equal.cong(Nat, Nat, t => N.nat_mul(n, t), dG, m, hd0)
        +hAG = B.Eq.subst(Nat, t => Mat.mat_shape(t, t, AG), N.nat_mul(n, dG), nm, eG, hAG_sh)
        +hAGs = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, AG), AG), N.nat_mul(n, dG), nm, eG, hAG_sym)
        +hAGi = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_mul(t, AG, AG), Mat.mat_id(t)), N.nat_mul(n, dG), nm, eG, hAG_inv)
        +Bt = zz_B_tilde(n, WH); +hBt = mat_kron_shape(n, n, m, m, Mat.mat_id(n), WH, Mat.mat_shape_id(n), hWH)
        +hBts = mat_kron_sym(n, m, Mat.mat_id(n), WH, Mat.mat_shape_id(n), hWH, mat_transpose_id(n), RM.rot_W_sym(~H))
        +Wzz = zz_W(n, m, AG, WH); +f_bar = RM.vec_avg(n, m, f); +hf_bar = RM.vec_avg_len(n, m, f)
        +fp = RM.cloud_par(n, m, f); +fq = RM.cloud_perp(n, m, f); +hfp = RM.cloud_par_len(n, m, f)
        +hfq = Equal.trans(Nat, RM.vec_len(fq), RM.vec_len(f), nm, Vec.qvec_sub_len(f, fp, Equal.trans(Nat, RM.vec_len(f), nm, RM.vec_len(fp), hf, Equal.sym(Nat, RM.vec_len(fp), nm, hfp))), hf)
        +y = RM.mat_vec(AG, fp); +hy = RM.mat_vec_len(nm, nm, AG, fp, hAG); +yp = RM.cloud_par(n, m, y); +yq = RM.cloud_perp(n, m, y); +hyp = RM.cloud_par_len(n, m, y)
        +hyq = Equal.trans(Nat, RM.vec_len(yq), RM.vec_len(y), nm, Vec.qvec_sub_len(y, yp, Equal.trans(Nat, RM.vec_len(y), nm, RM.vec_len(yp), hy, Equal.sym(Nat, RM.vec_len(yp), nm, hyp))), hy)
        +u = RM.mat_vec(Bt, y); +hu = RM.mat_vec_len(nm, nm, Bt, y, hBt); +v = RM.mat_vec(Bt, RM.mat_vec(AG, RM.mat_vec(Bt, fq))); +hv = RM.mat_vec_len(nm, nm, Bt, RM.mat_vec(AG, RM.mat_vec(Bt, fq)), hBt)
        +hBtf = Vec.qvec_eq_t3(RM.mat_vec(Bt, f), RM.mat_vec(Bt, Vec.qvec_add(fp, fq)), Vec.qvec_add(RM.mat_vec(Bt, fp), RM.mat_vec(Bt, fq)), Vec.qvec_add(fp, RM.mat_vec(Bt, fq)),
          RM.mat_vec_congr(Bt, Bt, f, Vec.qvec_add(fp, fq), Mat.mat_eq_refl(Bt), RM.cloud_decomp(n, m, f, hf)), RM.mat_vec_add(Bt, fp, fq, Equal.trans(Nat, RM.vec_len(fp), nm, RM.vec_len(fq), hfp, Equal.sym(Nat, RM.vec_len(fq), nm, hfq))),
          Vec.qvec_add_congr(RM.mat_vec(Bt, fp), fp, RM.mat_vec(Bt, fq), RM.mat_vec(Bt, fq), diag_blocks_lift_fix(n, m, WH, hWH, RM.rot_W_preserves_ones(~H), f_bar, hf_bar), Vec.qvec_eq_refl(RM.mat_vec(Bt, fq))))
        +hABf = Vec.qvec_eq_trans(RM.mat_vec(AG, RM.mat_vec(Bt, f)), RM.mat_vec(AG, Vec.qvec_add(fp, RM.mat_vec(Bt, fq))), Vec.qvec_add(y, RM.mat_vec(AG, RM.mat_vec(Bt, fq))),
          RM.mat_vec_congr(AG, AG, RM.mat_vec(Bt, f), Vec.qvec_add(fp, RM.mat_vec(Bt, fq)), Mat.mat_eq_refl(AG), hBtf),
          RM.mat_vec_add(AG, fp, RM.mat_vec(Bt, fq), Equal.trans(Nat, RM.vec_len(fp), nm, RM.vec_len(RM.mat_vec(Bt, fq)), hfp, Equal.sym(Nat, RM.vec_len(RM.mat_vec(Bt, fq)), nm, RM.mat_vec_len(nm, nm, Bt, fq, hBt)))))
        +hWuv = Vec.qvec_eq_t3(RM.mat_vec(Wzz, f), RM.mat_vec(Bt, RM.mat_vec(AG, RM.mat_vec(Bt, f))), RM.mat_vec(Bt, Vec.qvec_add(y, RM.mat_vec(AG, RM.mat_vec(Bt, fq)))), Vec.qvec_add(u, v),
          sandwich_act(nm, Bt, AG, hBt, hAG, f, hf), RM.mat_vec_congr(Bt, Bt, RM.mat_vec(AG, RM.mat_vec(Bt, f)), Vec.qvec_add(y, RM.mat_vec(AG, RM.mat_vec(Bt, fq))), Mat.mat_eq_refl(Bt), hABf),
          RM.mat_vec_add(Bt, y, RM.mat_vec(AG, RM.mat_vec(Bt, fq)), Equal.trans(Nat, RM.vec_len(y), nm, RM.vec_len(RM.mat_vec(AG, RM.mat_vec(Bt, fq))), hy, Equal.sym(Nat, RM.vec_len(RM.mat_vec(AG, RM.mat_vec(Bt, fq))), nm, RM.mat_vec_len(nm, nm, AG, RM.mat_vec(Bt, fq), hAG)))))
        +hBtyp = diag_blocks_lift_fix(n, m, WH, hWH, RM.rot_W_preserves_ones(~H), RM.vec_avg(n, m, y), RM.vec_avg_len(n, m, y))
        +hu_sp = Vec.qvec_eq_t3(u, RM.mat_vec(Bt, Vec.qvec_add(yp, yq)), Vec.qvec_add(RM.mat_vec(Bt, yp), RM.mat_vec(Bt, yq)), Vec.qvec_add(yp, RM.mat_vec(Bt, yq)),
          RM.mat_vec_congr(Bt, Bt, y, Vec.qvec_add(yp, yq), Mat.mat_eq_refl(Bt), RM.cloud_decomp(n, m, y, hy)), RM.mat_vec_add(Bt, yp, yq, Equal.trans(Nat, RM.vec_len(yp), nm, RM.vec_len(yq), hyp, Equal.sym(Nat, RM.vec_len(yq), nm, hyq))),
          Vec.qvec_add_congr(RM.mat_vec(Bt, yp), yp, RM.mat_vec(Bt, yq), RM.mat_vec(Bt, yq), hBtyp, Vec.qvec_eq_refl(RM.mat_vec(Bt, yq))))
        +horth_u = B.Q.eq_t3(Vec.qdot(yp, RM.mat_vec(Bt, yq)), Vec.qdot(RM.mat_vec(Bt, yp), yq), Vec.qdot(yp, yq), B.Q.zero(),
          mat_self_adjoint_of_sym(nm, Bt, hBt, hBts, yp, yq, hyp, hyq), Vec.qdot_congr(RM.mat_vec(Bt, yp), yp, yq, yq, hBtyp, Vec.qvec_eq_refl(yq)), RM.cloud_par_orth_perp(n, m, y, hm, hy))
        +hu_pyth = B.Q.eq_trans(RM.norm_sq(u), RM.norm_sq(Vec.qvec_add(yp, RM.mat_vec(Bt, yq))), B.Q.add(RM.norm_sq(yp), RM.norm_sq(RM.mat_vec(Bt, yq))),
          RM.norm_sq_congr(u, Vec.qvec_add(yp, RM.mat_vec(Bt, yq)), hu_sp), RM.norm_sq_add_orth(nm, yp, RM.mat_vec(Bt, yq), hyp, RM.mat_vec_len(nm, nm, Bt, yq, hBt), horth_u))
        +hWG_f = B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(WG, f_bar), RM.vec_avg(n, t, RM.mat_vec(AG, RM.vec_lift(t, f_bar)))), dG, m, hd0, hWG_def(f_bar, hf_bar))
        +qm = N.q_of_nat(m); +hqm_nn = B.Q.le_of_lt(B.Q.zero(), qm, N.q_of_nat_pos(m, hm))
        +hyp_le = B.Q.le_rw(B.Q.mul(RM.norm_sq(RM.mat_vec(WG, f_bar)), qm), RM.norm_sq(yp), B.Q.mul(B.Q.mul(sG, RM.norm_sq(f_bar)), qm), B.Q.mul(sG, RM.norm_sq(fp)),
          B.Q.eq_t3(B.Q.mul(RM.norm_sq(RM.mat_vec(WG, f_bar)), qm), B.Q.mul(qm, RM.norm_sq(RM.mat_vec(WG, f_bar))), B.Q.mul(qm, RM.norm_sq(RM.vec_avg(n, m, y))), RM.norm_sq(yp),
            B.Q.mul_comm(RM.norm_sq(RM.mat_vec(WG, f_bar)), qm), B.Q.mul_congr_r(qm, RM.norm_sq(RM.mat_vec(WG, f_bar)), RM.norm_sq(RM.vec_avg(n, m, y)), RM.norm_sq_congr(RM.mat_vec(WG, f_bar), RM.vec_avg(n, m, y), hWG_f)), B.Q.eq_sym(RM.norm_sq(yp), B.Q.mul(qm, RM.norm_sq(RM.vec_avg(n, m, y))), RM.cloud_par_norm_sq(n, m, y, hm))),
          B.Q.eq_trans(B.Q.mul(B.Q.mul(sG, RM.norm_sq(f_bar)), qm), B.Q.mul(sG, B.Q.mul(qm, RM.norm_sq(f_bar))), B.Q.mul(sG, RM.norm_sq(fp)),
            R.Ring.q_eq({Con{sG, Con{RM.norm_sq(f_bar), Con{qm, Nil{}}}} : R.QEnv()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{1}}}, {==}),
            B.Q.mul_congr_r(sG, B.Q.mul(qm, RM.norm_sq(f_bar)), RM.norm_sq(fp), B.Q.eq_sym(RM.norm_sq(fp), B.Q.mul(qm, RM.norm_sq(f_bar)), RM.cloud_par_norm_sq(n, m, f, hm)))),
          B.Q.le_mul_nonneg(RM.norm_sq(RM.mat_vec(WG, f_bar)), B.Q.mul(sG, RM.norm_sq(f_bar)), qm, hG0(f_bar, hf_bar, RM.cloud_avg_orth_const(n, m, f, hm, hf, horth)), hqm_nn))
        +hyq_le_fp = B.Q.le_rw(B.Q.add(B.Q.zero(), RM.norm_sq(yq)), RM.norm_sq(yq), B.Q.add(RM.norm_sq(yp), RM.norm_sq(yq)), RM.norm_sq(fp), B.Q.add_zero_l(RM.norm_sq(yq)),
          B.Q.eq_trans(B.Q.add(RM.norm_sq(yp), RM.norm_sq(yq)), RM.norm_sq(y), RM.norm_sq(fp), B.Q.eq_sym(RM.norm_sq(y), B.Q.add(RM.norm_sq(yp), RM.norm_sq(yq)), RM.cloud_pythagoras(n, m, y, hm, hy)), mat_preserves_norm_sq(nm, AG, hAG, hAGs, hAGi, fp, hfp)),
          B.Q.le_add_le(B.Q.zero(), RM.norm_sq(yp), RM.norm_sq(yq), RM.norm_sq(yq), RM.norm_sq_nonneg(yp), B.Q.le_refl(RM.norm_sq(yq))))
        +hBtyq_le = B.Q.le_trans(RM.norm_sq(RM.mat_vec(Bt, yq)), B.Q.mul(sH, RM.norm_sq(yq)), B.Q.mul(sH, RM.norm_sq(fp)), B_tilde_perp_bound(~H, ~sH, ~hH, n, y, hy),
          B.Q.le_rw(B.Q.mul(RM.norm_sq(yq), sH), B.Q.mul(sH, RM.norm_sq(yq)), B.Q.mul(RM.norm_sq(fp), sH), B.Q.mul(sH, RM.norm_sq(fp)), B.Q.mul_comm(RM.norm_sq(yq), sH), B.Q.mul_comm(RM.norm_sq(fp), sH), B.Q.le_mul_nonneg(RM.norm_sq(yq), RM.norm_sq(fp), sH, hyq_le_fp, hsH)))
        +hv_le = B.Q.le_trans(RM.norm_sq(v), RM.norm_sq(RM.mat_vec(Bt, fq)), B.Q.mul(sH, RM.norm_sq(fq)),
          B.Q.le_rw(RM.norm_sq(v), RM.norm_sq(v), RM.norm_sq(RM.mat_vec(AG, RM.mat_vec(Bt, fq))), RM.norm_sq(RM.mat_vec(Bt, fq)), B.Q.eq_refl(RM.norm_sq(v)), mat_preserves_norm_sq(nm, AG, hAG, hAGs, hAGi, RM.mat_vec(Bt, fq), RM.mat_vec_len(nm, nm, Bt, fq, hBt)),
            B_tilde_contraction(~H, n, RM.mat_vec(AG, RM.mat_vec(Bt, fq)), RM.mat_vec_len(nm, nm, AG, RM.mat_vec(Bt, fq), hAG))), B_tilde_perp_bound(~H, ~sH, ~hH, n, f, hf))
        +env = {Con{sG, Con{sH, Con{RM.norm_sq(RM.mat_vec(Wzz, f)), Con{RM.norm_sq(Vec.qvec_add(u, v)), Con{RM.norm_sq(u), Con{RM.norm_sq(v), Con{RM.norm_sq(yp), Con{RM.norm_sq(RM.mat_vec(Bt, yq)), Con{RM.norm_sq(fp), Con{RM.norm_sq(fq), Con{RM.norm_sq(f), Nil{}}}}}}}}}}}} : R.QEnv()}
        R.Ring.q_le_farkas(env, R.QV{2}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QV{10}}, B.Q.zero(), B.Q.nonneg_zero(),
          Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QV{3}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{4}}, R.QMul{R.QC{B.Q.two()}, R.QV{5}}}, RM.parallelogram_upper(nm, u, v, hu, hv)),
          Con{R.LeHyp.const(env, B.Q.two(), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), R.QV{6}, R.QMul{R.QV{0}, R.QV{8}}, hyp_le),
          Con{R.LeHyp.const(env, B.Q.two(), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), R.QV{7}, R.QMul{R.QV{1}, R.QV{8}}, hBtyq_le),
          Con{R.LeHyp.const(env, B.Q.two(), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), R.QV{5}, R.QMul{R.QV{1}, R.QV{9}}, hv_le),
          Con{R.LeHyp.const(env, B.Q.two(), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), R.QC{B.Q.zero()}, R.QMul{R.QV{0}, R.QV{9}}, B.Q.mul_nonneg(sG, RM.norm_sq(fq), hsG, RM.norm_sq_nonneg(fq))), Nil{}}}}}},
          Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{2}, R.QV{3}, RM.norm_sq_congr(RM.mat_vec(Wzz, f), Vec.qvec_add(u, v), hWuv)},
          Con{R.EqHyp{R.QC{B.Q.neg(B.Q.two())}, R.QV{4}, R.QAdd{R.QV{6}, R.QV{7}}, hu_pyth},
          Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QV{10}, R.QAdd{R.QV{8}, R.QV{9}}, RM.cloud_pythagoras(n, m, f, hm, hf)}, Nil{}}}}, Nil{}, {==})

def zigzag_spectral_bound(~G: RM.RotGraph, ~H: RM.RotGraph, ~sH: B.Q, ~hH: RM.HasSpectralBound(RM.RotGraph.n(H), RM.RotGraph.W(H), sH),
  +hdim: {RM.RotGraph.d(G) == RM.RotGraph.n(H) : Nat}, +sG: B.Q, +hsG: B.Q.nonneg(sG), +hsH: B.Q.nonneg(sH), hG: RM.HasSpectralBound(RM.RotGraph.n(G), RM.RotGraph.W(G), sG)) ->
  RM.HasSpectralBound(N.nat_mul(RM.RotGraph.n(G), RM.RotGraph.n(H)), RM.RotGraph.W(rot_zigzag(~G, ~H, hdim)), B.Q.mul(B.Q.two(), B.Q.add(sG, sH))):
  zigzag_spectral_bound_step(~H, ~sH, ~hH, G, hdim, sG, hsG, hsH, hG)
