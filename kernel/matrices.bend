import Base
import ./rationals.bend as B
import ./naturals.bend as N
import ./vectors.bend as V

# ============================================================================
# Theory of N (`ToN`) — Rational Matrix Algebra (`categories/matrices.bend`)
#
# Built on `rationals.bend`, `polynomials.bend`, `naturals.bend`, and
# `vectors.bend` in 100% pure, terminating Bend 2:
#   1. Shape, indexing, equivalence (`mat_shape`, `mat_at`, `mat_eq_*`).
#   2. Operations (`mat_zero`, `mat_neg`, `mat_add`, `mat_transpose`,
#      `mat_mul`, `mat_id`, `mat_trace`, `mat_inner`, `mat_is_skew`, `mat_flatten`).
#   3. Transpose entry law & involutivity (`mat_at_transpose`, `mat_transpose_involutive`).
#   4. Trace laws & skew-symmetry (`mat_trace_transpose`, `mat_skew_trace_zero`).
#   5. Frobenius inner product via flattened rows (`mat_inner_sym`,
#      `mat_inner_self_nonneg`, `mat_inner_self_zero_imp_zero`).
#   6. Odd-dim `A^2 = -I` determinant obstruction (`mat_odd_sq_neg_id_det_impossible`)
#      and concrete 2x2 witness `mat_J2`.
# ============================================================================

# --- 1. Matrix Shape, Indexing, Equivalence & Zero Predicate ---

def mat_shape(r: Nat, c: Nat, M: V.QMat()) -> Data:
  B.PAnd<&2, &2, {V.list_len(V.QVec(), M) == r : Nat}, V.AllLen(c, M)>

def mat_at(M: V.QMat(), i: Nat, j: Nat) -> B.Q:
  match M i:
    case Nil{} _: B.Q.zero()
    case Con{row, _} 0n: V.qvec_at(row, j)
    case Con{_, rest} 1n+i1: mat_at(rest, i1, j)

def mat_eq(A: V.QMat(), B: V.QMat()) -> Data:
  match A B:
    case Nil{} Nil{}: Unit
    case Con{+r1, t1} Con{+r2, t2}: B.PAnd<&2, &2, V.qvec_eq(r1, r2), mat_eq(t1, t2)>
    case _ _: Empty

def mat_eq_refl(+A: V.QMat()) -> mat_eq(A, A):
  match A:
    case Nil{}: Unit{}
    case Con{+r, t}: B.AndIntro{V.qvec_eq_refl(r), mat_eq_refl(t)}

def mat_eq_sym(+A: V.QMat(), +B: V.QMat(), h: mat_eq(A, B)) -> mat_eq(B, A):
  match A B h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Empty, e)
    case Con{_, _} Nil{} e: B.Empty.elim(Empty, e)
    case Con{+r1, t1} Con{+r2, t2} B.AndIntro{hr, ht}:
      B.AndIntro{V.qvec_eq_sym(r1, r2, hr), mat_eq_sym(t1, t2, ht)}

def mat_eq_trans(+A: V.QMat(), +B: V.QMat(), +C: V.QMat(),
  h1: mat_eq(A, B), h2: mat_eq(B, C)) -> mat_eq(A, C):
  match A B C h1 h2:
    case Nil{} Nil{} Nil{} _ _: Unit{}
    case Nil{} Nil{} Con{_, _} _ e: B.Empty.elim(Empty, e)
    case Nil{} Con{_, _} _ e _: B.Empty.elim(mat_eq(Nil{}, C), e)
    case Con{_, _} Nil{} _ e _: B.Empty.elim(mat_eq(A, C), e)
    case Con{_, _} Con{_, _} Nil{} _ e: B.Empty.elim(Empty, e)
    case Con{+r1, t1} Con{+r2, t2} Con{+r3, t3} B.AndIntro{h1r, h1t} B.AndIntro{h2r, h2t}:
      B.AndIntro{V.qvec_eq_trans(r1, r2, r3, h1r, h2r), mat_eq_trans(t1, t2, t3, h1t, h2t)}

def mat_eq_of_eq(+A: V.QMat(), +B: V.QMat(), h: {A == B : V.QMat()}) -> mat_eq(A, B):
  %h : mat_eq(A, _)
  mat_eq_refl(A)

def qvec_at_eq_of_eq(+u: V.QVec(), +v: V.QVec(), h: V.qvec_eq(u, v), +j: Nat) ->
  B.Q.eq(V.qvec_at(u, j), V.qvec_at(v, j)):
  match u v h j:
    case Nil{} Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{_, _} e _: B.Empty.elim(B.Q.eq(B.Q.zero(), V.qvec_at(v, j)), e)
    case Con{_, _} Nil{} e _: B.Empty.elim(B.Q.eq(V.qvec_at(u, j), B.Q.zero()), e)
    case Con{_, _} Con{_, _} B.AndIntro{h0, _} 0n: h0
    case Con{_, xs} Con{_, ys} B.AndIntro{_, hr} 1n+j1: qvec_at_eq_of_eq(xs, ys, hr, j1)

def mat_at_eq_of_eq(+A: V.QMat(), +B: V.QMat(), h: mat_eq(A, B), +i: Nat, +j: Nat) ->
  B.Q.eq(mat_at(A, i, j), mat_at(B, i, j)):
  match A B h i:
    case Nil{} Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{_, _} e _: B.Empty.elim(B.Q.eq(B.Q.zero(), mat_at(B, i, j)), e)
    case Con{_, _} Nil{} e _: B.Empty.elim(B.Q.eq(mat_at(A, i, j), B.Q.zero()), e)
    case Con{+r1, _} Con{+r2, _} B.AndIntro{hr, _} 0n: qvec_at_eq_of_eq(r1, r2, hr, j)
    case Con{_, t1} Con{_, t2} B.AndIntro{_, ht} 1n+i1: mat_at_eq_of_eq(t1, t2, ht, i1, j)

def mat_all_zero(M: V.QMat()) -> Data:
  match M:
    case Nil{}: Unit
    case Con{+row, rest}: B.PAnd<&2, &2, V.AllZero(row), mat_all_zero(rest)>

# --- 2. Matrix Operations & Shape Preservation ---

def mat_zero(+r: Nat, +c: Nat) -> V.QMat():
  match r:
    case 0n: Nil{}
    case 1n+r1: Con{V.qvec_zero(c), mat_zero(r1, c)}

def mat_neg(M: V.QMat()) -> V.QMat():
  match M:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{V.qvec_neg(row), mat_neg(rest)}

def mat_add(A: V.QMat(), B: V.QMat()) -> V.QMat():
  match A B:
    case Nil{} _: Nil{}
    case Con{_, _} Nil{}: Nil{}
    case Con{r1, t1} Con{r2, t2}: Con{V.qvec_add(r1, r2), mat_add(t1, t2)}

def mat_transpose(+cols: Nat, +M: V.QMat()) -> V.QMat():
  match cols:
    case 0n: Nil{}
    case 1n+c1: Con{V.mat_col0(M), mat_transpose(c1, V.mat_drop_col0(M))}

def mat_mul_row(+row: V.QVec(), Bt: V.QMat()) -> V.QVec():
  match Bt:
    case Nil{}: Nil{}
    case Con{col, rest}: Con{V.qdot(row, col), mat_mul_row(row, rest)}

def mat_mul_t(A: V.QMat(), +Bt: V.QMat()) -> V.QMat():
  match A:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{mat_mul_row(row, Bt), mat_mul_t(rest, Bt)}

def mat_mul(+colsB: Nat, +A: V.QMat(), +B: V.QMat()) -> V.QMat():
  mat_mul_t(A, mat_transpose(colsB, B))

def qvec_basis(+len: Nat, +i: Nat) -> V.QVec():
  match len i:
    case 0n _: Nil{}
    case 1n+m 0n: Con{B.Q.one(), V.qvec_zero(m)}
    case 1n+m 1n+i1: Con{B.Q.zero(), qvec_basis(m, i1)}

def mat_id.go(+cols: Nat, +rem: Nat, +row_idx: Nat) -> V.QMat():
  match rem:
    case 0n: Nil{}
    case 1n+r1: Con{qvec_basis(cols, row_idx), mat_id.go(cols, r1, 1n+row_idx)}

def mat_id(+n: Nat) -> V.QMat():
  mat_id.go(n, n, 0n)

def mat_trace.go(M: V.QMat(), +col: Nat) -> B.Q:
  match M:
    case Nil{}: B.Q.zero()
    case Con{row, rest}: B.Q.add(V.qvec_at(row, col), mat_trace.go(rest, 1n+col))

def mat_trace(M: V.QMat()) -> B.Q:
  mat_trace.go(M, 0n)

# Frobenius / Trace Inner Product: `mat_inner(n, A, B) = tr(A^T B)`.
def mat_inner(+n: Nat, +A: V.QMat(), +B: V.QMat()) -> B.Q:
  mat_trace(mat_mul(n, mat_transpose(n, A), B))

# Skew-symmetry predicate: `A^T == -A`.
def mat_is_skew(+n: Nat, +A: V.QMat()) -> Data:
  mat_eq(mat_transpose(n, A), mat_neg(A))

# Row-major flattening of a matrix into a single vector in Q^{r*c}.
def mat_flatten(M: V.QMat()) -> V.QVec():
  match M:
    case Nil{}: Nil{}
    case Con{row, rest}: V.list_append(B.Q, row, mat_flatten(rest))

# --- Shape Preservation & Zero Matrix Equivalence ---

def mat_zero_rows(+r: Nat, +c: Nat) -> {V.list_len(V.QVec(), mat_zero(r, c)) == r : Nat}:
  match r:
    case 0n: {==}
    case 1n+r1: Equal.cong(Nat, Nat, t => 1n+t, V.list_len(V.QVec(), mat_zero(r1, c)), r1, mat_zero_rows(r1, c))

def mat_zero_all_len(+r: Nat, +c: Nat) -> V.AllLen(c, mat_zero(r, c)):
  match r:
    case 0n: Unit{}
    case 1n+r1: B.AndIntro{V.qvec_zero_len(c), mat_zero_all_len(r1, c)}

def mat_shape_zero(+r: Nat, +c: Nat) -> mat_shape(r, c, mat_zero(r, c)):
  B.AndIntro{mat_zero_rows(r, c), mat_zero_all_len(r, c)}

def qvec_all_zero_imp_eq_zero(+c: Nat, +v: V.QVec(),
  hlen: {V.qvec_len(v) == c : Nat}, hz: V.AllZero(v)) -> V.qvec_eq(v, V.qvec_zero(c)):
  match c v hlen hz:
    case 0n Nil{} _ _: Unit{}
    case 0n Con{_, xs} h0 _: B.Empty.elim(V.qvec_eq(v, Nil{}), N.nat_succ_ne_zero(V.qvec_len(xs), h0))
    case 1n+c1 Nil{} h0 _: B.Empty.elim(V.qvec_eq(Nil{}, V.qvec_zero(1n+c1)), N.nat_zero_ne_succ(c1, h0))
    case 1n+c1 Con{_, xs} h1 B.AndIntro{hx, hxr}:
      B.AndIntro{hx, qvec_all_zero_imp_eq_zero(c1, xs, N.nat_succ_inj(V.qvec_len(xs), c1, h1), hxr)}

def mat_all_zero_imp_eq_zero(+r: Nat, +c: Nat, +M: V.QMat(),
  hshape: mat_shape(r, c, M), hz: mat_all_zero(M)) -> mat_eq(M, mat_zero(r, c)):
  match r M hshape hz:
    case 0n Nil{} _ _: Unit{}
    case 0n Con{_, rest} B.AndIntro{h0, _} _:
      B.Empty.elim(mat_eq(M, Nil{}), N.nat_succ_ne_zero(V.list_len(V.QVec(), rest), h0))
    case 1n+r1 Nil{} B.AndIntro{h0, _} _:
      B.Empty.elim(mat_eq(Nil{}, mat_zero(1n+r1, c)), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+row, rest} B.AndIntro{hl, B.AndIntro{hrow, hrest}} B.AndIntro{hzr, hzt}:
      B.AndIntro{qvec_all_zero_imp_eq_zero(c, row, hrow, hzr),
        mat_all_zero_imp_eq_zero(r1, c, rest, B.AndIntro{N.nat_succ_inj(V.list_len(V.QVec(), rest), r1, hl), hrest}, hzt)}

def all_len_neg(+c: Nat, +M: V.QMat(), h: V.AllLen(c, M)) -> V.AllLen(c, mat_neg(M)):
  match M h:
    case Nil{} _: Unit{}
    case Con{+row, rest} B.AndIntro{hr, ht}:
      B.AndIntro{Equal.trans(Nat, V.qvec_len(V.qvec_neg(row)), V.qvec_len(row), c, V.qvec_neg_len(row), hr),
        all_len_neg(c, rest, ht)}

def mat_neg_rows(+M: V.QMat()) -> {V.list_len(V.QVec(), mat_neg(M)) == V.list_len(V.QVec(), M) : Nat}:
  match M:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, t => 1n+t, V.list_len(V.QVec(), mat_neg(rest)), V.list_len(V.QVec(), rest), mat_neg_rows(rest))

def mat_shape_neg(+r: Nat, +c: Nat, +M: V.QMat(), h: mat_shape(r, c, M)) -> mat_shape(r, c, mat_neg(M)):
  match h:
    case B.AndIntro{hr, hc}:
      B.AndIntro{Equal.trans(Nat, V.list_len(V.QVec(), mat_neg(M)), V.list_len(V.QVec(), M), r, mat_neg_rows(M), hr),
        all_len_neg(c, M, hc)}

def mat_shape_add(+r: Nat, +c: Nat, +A: V.QMat(), +B: V.QMat(),
  ha: mat_shape(r, c, A), hb: mat_shape(r, c, B)) -> mat_shape(r, c, mat_add(A, B)):
  match r A B ha hb:
    case 0n Nil{} Nil{} _ _: B.AndIntro{{==}, Unit{}}
    case 0n Con{_, t1} _ B.AndIntro{h0, _} _:
      B.Empty.elim(mat_shape(0n, c, mat_add(A, B)), N.nat_succ_ne_zero(V.list_len(V.QVec(), t1), h0))
    case 0n _ Con{_, t2} _ B.AndIntro{h0, _}:
      B.Empty.elim(mat_shape(0n, c, mat_add(A, B)), N.nat_succ_ne_zero(V.list_len(V.QVec(), t2), h0))
    case 1n+r1 Nil{} _ B.AndIntro{h0, _} _:
      B.Empty.elim(mat_shape(1n+r1, c, Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 _ Nil{} _ B.AndIntro{h0, _}:
      B.Empty.elim(mat_shape(1n+r1, c, mat_add(A, Nil{})), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+rA, tA} Con{+rB, tB} B.AndIntro{hlA, B.AndIntro{+hcA, htA}} B.AndIntro{hlB, B.AndIntro{+hcB, htB}}:
      +ih = mat_shape_add(r1, c, tA, tB,
        B.AndIntro{N.nat_succ_inj(V.list_len(V.QVec(), tA), r1, hlA), htA},
        B.AndIntro{N.nat_succ_inj(V.list_len(V.QVec(), tB), r1, hlB), htB})
      +hlen_ab = Equal.trans(Nat, V.qvec_len(rA), c, V.qvec_len(rB), hcA, Equal.sym(Nat, V.qvec_len(rB), c, hcB))
      +hrow = Equal.trans(Nat, V.qvec_len(V.qvec_add(rA, rB)), V.qvec_len(rA), c, V.qvec_add_len(rA, rB, hlen_ab), hcA)
      B.AndIntro{
        Equal.cong(Nat, Nat, t => 1n+t, V.list_len(V.QVec(), mat_add(tA, tB)), r1,
          B.PAnd.fst(&2, &2, {V.list_len(V.QVec(), mat_add(tA, tB)) == r1 : Nat}, V.AllLen(c, mat_add(tA, tB)), ih)),
        B.AndIntro{hrow,
          B.PAnd.snd(&2, &2, {V.list_len(V.QVec(), mat_add(tA, tB)) == r1 : Nat}, V.AllLen(c, mat_add(tA, tB)), ih)}}

def mat_transpose_rows(+c: Nat, +M: V.QMat()) -> {V.list_len(V.QVec(), mat_transpose(c, M)) == c : Nat}:
  match c:
    case 0n: {==}
    case 1n+c1:
      Equal.cong(Nat, Nat, t => 1n+t, V.list_len(V.QVec(), mat_transpose(c1, V.mat_drop_col0(M))), c1,
        mat_transpose_rows(c1, V.mat_drop_col0(M)))

def mat_transpose_all_len(+c: Nat, +r: Nat, +M: V.QMat(),
  +hr: {V.list_len(V.QVec(), M) == r : Nat}) -> V.AllLen(r, mat_transpose(c, M)):
  match c:
    case 0n: Unit{}
    case 1n+c1:
      B.AndIntro{Equal.trans(Nat, V.qvec_len(V.mat_col0(M)), V.list_len(V.QVec(), M), r, V.mat_col0_len(M), hr),
        mat_transpose_all_len(c1, r, V.mat_drop_col0(M),
          Equal.trans(Nat, V.list_len(V.QVec(), V.mat_drop_col0(M)), V.list_len(V.QVec(), M), r, V.mat_drop_col0_len(M), hr))}

def mat_shape_transpose(+r: Nat, +c: Nat, +M: V.QMat(), +h: mat_shape(r, c, M)) ->
  mat_shape(c, r, mat_transpose(c, M)):
  match h:
    case B.AndIntro{+hr, _}: B.AndIntro{mat_transpose_rows(c, M), mat_transpose_all_len(c, r, M, hr)}

def mat_mul_row_len(+row: V.QVec(), +Bt: V.QMat()) ->
  {V.qvec_len(mat_mul_row(row, Bt)) == V.list_len(V.QVec(), Bt) : Nat}:
  match Bt:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, t => 1n+t, V.qvec_len(mat_mul_row(row, rest)), V.list_len(V.QVec(), rest), mat_mul_row_len(row, rest))

def mat_mul_t_rows(+A: V.QMat(), +Bt: V.QMat()) ->
  {V.list_len(V.QVec(), mat_mul_t(A, Bt)) == V.list_len(V.QVec(), A) : Nat}:
  match A:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, t => 1n+t, V.list_len(V.QVec(), mat_mul_t(rest, Bt)), V.list_len(V.QVec(), rest), mat_mul_t_rows(rest, Bt))

def mat_mul_t_all_len(+c: Nat, +A: V.QMat(), +Bt: V.QMat(),
  +hbt: {V.list_len(V.QVec(), Bt) == c : Nat}) -> V.AllLen(c, mat_mul_t(A, Bt)):
  match A:
    case Nil{}: Unit{}
    case Con{+row, rest}:
      B.AndIntro{Equal.trans(Nat, V.qvec_len(mat_mul_row(row, Bt)), V.list_len(V.QVec(), Bt), c, mat_mul_row_len(row, Bt), hbt),
        mat_mul_t_all_len(c, rest, Bt, hbt)}

def mat_shape_mul(+r: Nat, +k: Nat, +c: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: mat_shape(r, k, A), +hb: mat_shape(k, c, B)) -> mat_shape(r, c, mat_mul(c, A, B)):
  match ha:
    case B.AndIntro{hra, _}:
      B.AndIntro{
        Equal.trans(Nat, V.list_len(V.QVec(), mat_mul_t(A, mat_transpose(c, B))), V.list_len(V.QVec(), A), r,
          mat_mul_t_rows(A, mat_transpose(c, B)), hra),
        mat_mul_t_all_len(c, A, mat_transpose(c, B), mat_transpose_rows(c, B))}

def qvec_basis_len(+n: Nat, +i: Nat) -> {V.qvec_len(qvec_basis(n, i)) == n : Nat}:
  match n i:
    case 0n _: {==}
    case 1n+m 0n: Equal.cong(Nat, Nat, t => 1n+t, V.qvec_len(V.qvec_zero(m)), m, V.qvec_zero_len(m))
    case 1n+m 1n+i1: Equal.cong(Nat, Nat, t => 1n+t, V.qvec_len(qvec_basis(m, i1)), m, qvec_basis_len(m, i1))

def mat_id_go_shape(+cols: Nat, +rem: Nat, +row_idx: Nat) -> mat_shape(rem, cols, mat_id.go(cols, rem, row_idx)):
  match rem:
    case 0n: B.AndIntro{{==}, Unit{}}
    case 1n+r1:
      +ih = mat_id_go_shape(cols, r1, 1n+row_idx)
      B.AndIntro{
        Equal.cong(Nat, Nat, t => 1n+t, V.list_len(V.QVec(), mat_id.go(cols, r1, 1n+row_idx)), r1,
          B.PAnd.fst(&2, &2, {V.list_len(V.QVec(), mat_id.go(cols, r1, 1n+row_idx)) == r1 : Nat},
            V.AllLen(cols, mat_id.go(cols, r1, 1n+row_idx)), ih)),
        B.AndIntro{qvec_basis_len(cols, row_idx),
          B.PAnd.snd(&2, &2, {V.list_len(V.QVec(), mat_id.go(cols, r1, 1n+row_idx)) == r1 : Nat},
            V.AllLen(cols, mat_id.go(cols, r1, 1n+row_idx)), ih)}}

def mat_shape_id(+n: Nat) -> mat_shape(n, n, mat_id(n)):
  mat_id_go_shape(n, n, 0n)

# --- 3. Entry-Wise Transpose & Structural Transpose Involutivity `(M^T)^T == M` ---

def qvec_at_neg(+v: V.QVec(), +j: Nat) -> B.Q.eq(V.qvec_at(V.qvec_neg(v), j), B.Q.neg(V.qvec_at(v, j))):
  match v j:
    case Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Con{+x, _} 0n: B.Q.eq_refl(B.Q.neg(x))
    case Con{_, xs} 1n+j1: qvec_at_neg(xs, j1)

def qvec_at_col0(+M: V.QMat(), +i: Nat) -> {V.qvec_at(V.mat_col0(M), i) == mat_at(M, i, 0n) : B.Q}:
  match M i:
    case Nil{} _: {==}
    case Con{Nil{}, _} 0n: {==}
    case Con{Con{_, _}, _} 0n: {==}
    case Con{_, rest} 1n+i1: qvec_at_col0(rest, i1)

def mat_at_drop_col0(+M: V.QMat(), +i: Nat, +j: Nat) -> {mat_at(V.mat_drop_col0(M), i, j) == mat_at(M, i, 1n+j) : B.Q}:
  match M i:
    case Nil{} _: {==}
    case Con{Nil{}, _} 0n: {==}
    case Con{Con{_, _}, _} 0n: {==}
    case Con{_, rest} 1n+i1: mat_at_drop_col0(rest, i1, j)

def qvec_at_len_zero(+v: V.QVec(), h: {V.qvec_len(v) == 0n : Nat}, +j: Nat) -> {V.qvec_at(v, j) == B.Q.zero() : B.Q}:
  match v h:
    case Nil{} _: {==}
    case Con{_, xs} h0: B.Empty.elim({V.qvec_at(v, j) == B.Q.zero() : B.Q}, N.nat_succ_ne_zero(V.qvec_len(xs), h0))

def mat_at_col_zero(+M: V.QMat(), hall: V.AllLen(0n, M), +i: Nat, +j: Nat) -> {mat_at(M, i, j) == B.Q.zero() : B.Q}:
  match M hall i:
    case Nil{} _ _: {==}
    case Con{+row, _} B.AndIntro{hr, _} 0n: qvec_at_len_zero(row, hr, j)
    case Con{_, rest} B.AndIntro{_, ht} 1n+i1: mat_at_col_zero(rest, ht, i1, j)

def mat_at_transpose(+c: Nat, +M: V.QMat(), hall: V.AllLen(c, M), +i: Nat, +j: Nat) ->
  {mat_at(mat_transpose(c, M), i, j) == mat_at(M, j, i) : B.Q}:
  match c i:
    case 0n _: Equal.sym(B.Q, mat_at(M, j, i), B.Q.zero(), mat_at_col_zero(M, hall, j, i))
    case 1n+_ 0n: qvec_at_col0(M, j)
    case 1n+c1 1n+i1:
      Equal.trans(B.Q, mat_at(mat_transpose(c1, V.mat_drop_col0(M)), i1, j), mat_at(V.mat_drop_col0(M), j, i1), mat_at(M, j, 1n+i1),
        mat_at_transpose(c1, V.mat_drop_col0(M), V.mat_drop_col0_all_len(c1, M, hall), i1, j), mat_at_drop_col0(M, j, i1))

def mat_add_comm(+A: V.QMat(), +B: V.QMat()) -> mat_eq(mat_add(A, B), mat_add(B, A)):
  match A B:
    case Nil{} Nil{}: Unit{}
    case Nil{} Con{_, _}: Unit{}
    case Con{_, _} Nil{}: Unit{}
    case Con{+r1, t1} Con{+r2, t2}: B.AndIntro{V.qvec_add_comm(r1, r2), mat_add_comm(t1, t2)}

def mat_col0_transpose_cons(+c: Nat, +row: V.QVec(), +rest: V.QMat(),
  hrow: {V.qvec_len(row) == c : Nat}) -> {V.mat_col0(mat_transpose(c, Con{row, rest})) == row : V.QVec()}:
  match c row hrow:
    case 0n Nil{} _: {==}
    case 0n Con{_, xs} h0: B.Empty.elim({Nil{} == row : V.QVec()}, N.nat_succ_ne_zero(V.qvec_len(xs), h0))
    case 1n+c1 Nil{} h0:
      B.Empty.elim({V.mat_col0(mat_transpose(1n+c1, Con{Nil{}, rest})) == Nil{} : V.QVec()}, N.nat_zero_ne_succ(c1, h0))
    case 1n+c1 Con{+x, +xs} h1:
      Equal.cong(V.QVec(), V.QVec(), t => Con{x, t}, V.mat_col0(mat_transpose(c1, Con{xs, V.mat_drop_col0(rest)})), xs,
        mat_col0_transpose_cons(c1, xs, V.mat_drop_col0(rest), N.nat_succ_inj(V.qvec_len(xs), c1, h1)))

def mat_drop_col0_transpose_cons(+c: Nat, +row: V.QVec(), +rest: V.QMat()) ->
  {V.mat_drop_col0(mat_transpose(c, Con{row, rest})) == mat_transpose(c, rest) : V.QMat()}:
  match c:
    case 0n: {==}
    case 1n+c1:
      Equal.cong(V.QMat(), V.QMat(), t => Con{V.mat_col0(rest), t},
        V.mat_drop_col0(mat_transpose(c1, Con{V.qvec_tail(row), V.mat_drop_col0(rest)})),
        mat_transpose(c1, V.mat_drop_col0(rest)),
        mat_drop_col0_transpose_cons(c1, V.qvec_tail(row), V.mat_drop_col0(rest)))

def mat_transpose_involutive_eq(+r: Nat, +c: Nat, +M: V.QMat(), h: mat_shape(r, c, M)) ->
  {mat_transpose(r, mat_transpose(c, M)) == M : V.QMat()}:
  match r M h:
    case 0n Nil{} _: {==}
    case 0n Con{_, rest} B.AndIntro{h0, _}:
      B.Empty.elim({Nil{} == M : V.QMat()}, N.nat_succ_ne_zero(V.list_len(V.QVec(), rest), h0))
    case 1n+r1 Nil{} B.AndIntro{h0, _}:
      B.Empty.elim({mat_transpose(1n+r1, mat_transpose(c, Nil{})) == Nil{} : V.QMat()}, N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+row, +rest} B.AndIntro{hl, B.AndIntro{hrow, hrest}}:
      +hcol = mat_col0_transpose_cons(c, row, rest, hrow)
      +hdrop = mat_drop_col0_transpose_cons(c, row, rest)
      +ih = mat_transpose_involutive_eq(r1, c, rest, B.AndIntro{N.nat_succ_inj(V.list_len(V.QVec(), rest), r1, hl), hrest})
      +htail = Equal.trans(V.QMat(), mat_transpose(r1, V.mat_drop_col0(mat_transpose(c, Con{row, rest}))),
        mat_transpose(r1, mat_transpose(c, rest)), rest,
        Equal.cong(V.QMat(), V.QMat(), t => mat_transpose(r1, t),
          V.mat_drop_col0(mat_transpose(c, Con{row, rest})), mat_transpose(c, rest), hdrop), ih)
      Equal.trans(V.QMat(),
        Con{V.mat_col0(mat_transpose(c, Con{row, rest})), mat_transpose(r1, V.mat_drop_col0(mat_transpose(c, Con{row, rest})))},
        Con{row, mat_transpose(r1, V.mat_drop_col0(mat_transpose(c, Con{row, rest})))}, Con{row, rest},
        Equal.cong(V.QVec(), V.QMat(), t => Con{t, mat_transpose(r1, V.mat_drop_col0(mat_transpose(c, Con{row, rest})))},
          V.mat_col0(mat_transpose(c, Con{row, rest})), row, hcol),
        Equal.cong(V.QMat(), V.QMat(), t => Con{row, t},
          mat_transpose(r1, V.mat_drop_col0(mat_transpose(c, Con{row, rest}))), rest, htail))

def mat_transpose_involutive(+r: Nat, +c: Nat, +M: V.QMat(), h: mat_shape(r, c, M)) ->
  mat_eq(mat_transpose(r, mat_transpose(c, M)), M):
  mat_eq_of_eq(mat_transpose(r, mat_transpose(c, M)), M, mat_transpose_involutive_eq(r, c, M, h))

def mat_head(M: V.QMat()) -> V.QVec():
  match M:
    case Nil{}: Nil{}
    case Con{r, _}: r

def mat_tail(M: V.QMat()) -> V.QMat():
  match M:
    case Nil{}: Nil{}
    case Con{_, t}: t

def mat_take(+d: Nat, M: V.QMat()) -> V.QMat():
  match d M:
    case 0n _: Nil{}
    case 1n+_ Nil{}: Nil{}
    case 1n+d1 Con{h, t}: Con{h, mat_take(d1, t)}

def mat_drop(+d: Nat, M: V.QMat()) -> V.QMat():
  match d M:
    case 0n _: M
    case 1n+_ Nil{}: Nil{}
    case 1n+d1 Con{_, t}: mat_drop(d1, t)

def mat_col0_congr(+A: V.QMat(), +B: V.QMat(), h: mat_eq(A, B)) -> V.qvec_eq(V.mat_col0(A), V.mat_col0(B)):
  match A B h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Empty, e)
    case Con{_, _} Nil{} e: B.Empty.elim(Empty, e)
    case Con{Nil{}, t1} Con{Nil{}, t2} B.AndIntro{_, ht}: B.AndIntro{B.Q.eq_refl(B.Q.zero()), mat_col0_congr(t1, t2, ht)}
    case Con{Nil{}, _} Con{Con{_, _}, _} B.AndIntro{e, _}: B.Empty.elim(V.qvec_eq(V.mat_col0(A), V.mat_col0(B)), e)
    case Con{Con{_, _}, _} Con{Nil{}, _} B.AndIntro{e, _}: B.Empty.elim(V.qvec_eq(V.mat_col0(A), V.mat_col0(B)), e)
    case Con{Con{_, _}, t1} Con{Con{_, _}, t2} B.AndIntro{B.AndIntro{hx, _}, ht}: B.AndIntro{hx, mat_col0_congr(t1, t2, ht)}

def mat_drop_col0_congr(+A: V.QMat(), +B: V.QMat(), h: mat_eq(A, B)) -> mat_eq(V.mat_drop_col0(A), V.mat_drop_col0(B)):
  match A B h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Empty, e)
    case Con{_, _} Nil{} e: B.Empty.elim(Empty, e)
    case Con{Nil{}, t1} Con{Nil{}, t2} B.AndIntro{_, ht}: B.AndIntro{Unit{}, mat_drop_col0_congr(t1, t2, ht)}
    case Con{Nil{}, _} Con{Con{_, _}, _} B.AndIntro{e, _}: B.Empty.elim(mat_eq(V.mat_drop_col0(A), V.mat_drop_col0(B)), e)
    case Con{Con{_, _}, _} Con{Nil{}, _} B.AndIntro{e, _}: B.Empty.elim(mat_eq(V.mat_drop_col0(A), V.mat_drop_col0(B)), e)
    case Con{Con{_, _}, t1} Con{Con{_, _}, t2} B.AndIntro{B.AndIntro{_, hxs}, ht}: B.AndIntro{hxs, mat_drop_col0_congr(t1, t2, ht)}

def mat_transpose_congr(+c: Nat, +A: V.QMat(), +B: V.QMat(), +h: mat_eq(A, B)) -> mat_eq(mat_transpose(c, A), mat_transpose(c, B)):
  match c:
    case 0n: Unit{}
    case 1n+c1: B.AndIntro{mat_col0_congr(A, B, h), mat_transpose_congr(c1, V.mat_drop_col0(A), V.mat_drop_col0(B), mat_drop_col0_congr(A, B, h))}

# --- 4. Trace Laws & Skew-Symmetry ---

def mat_trace_go_congr(+A: V.QMat(), +B: V.QMat(), +col: Nat, h: mat_eq(A, B)) ->
  B.Q.eq(mat_trace.go(A, col), mat_trace.go(B, col)):
  match A B h:
    case Nil{} Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{_, _} e: B.Empty.elim(B.Q.eq(B.Q.zero(), mat_trace.go(B, col)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(B.Q.eq(mat_trace.go(A, col), B.Q.zero()), e)
    case Con{+r1, t1} Con{+r2, t2} B.AndIntro{hr, ht}:
      B.Q.add_congr(V.qvec_at(r1, col), V.qvec_at(r2, col),
        mat_trace.go(t1, 1n+col), mat_trace.go(t2, 1n+col),
        qvec_at_eq_of_eq(r1, r2, hr, col), mat_trace_go_congr(t1, t2, 1n+col, ht))

def mat_trace_congr(+A: V.QMat(), +B: V.QMat(), h: mat_eq(A, B)) -> B.Q.eq(mat_trace(A), mat_trace(B)):
  mat_trace_go_congr(A, B, 0n, h)

def mat_trace_go_neg(+A: V.QMat(), +col: Nat) -> B.Q.eq(mat_trace.go(mat_neg(A), col), B.Q.neg(mat_trace.go(A, col))):
  match A:
    case Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{+row, rest}:
      B.Q.eq_trans(
        B.Q.add(V.qvec_at(V.qvec_neg(row), col), mat_trace.go(mat_neg(rest), 1n+col)),
        B.Q.add(B.Q.neg(V.qvec_at(row, col)), B.Q.neg(mat_trace.go(rest, 1n+col))),
        B.Q.neg(B.Q.add(V.qvec_at(row, col), mat_trace.go(rest, 1n+col))),
        B.Q.add_congr(V.qvec_at(V.qvec_neg(row), col), B.Q.neg(V.qvec_at(row, col)),
          mat_trace.go(mat_neg(rest), 1n+col), B.Q.neg(mat_trace.go(rest, 1n+col)),
          qvec_at_neg(row, col), mat_trace_go_neg(rest, 1n+col)),
        B.Q.eq_sym(B.Q.neg(B.Q.add(V.qvec_at(row, col), mat_trace.go(rest, 1n+col))),
          B.Q.add(B.Q.neg(V.qvec_at(row, col)), B.Q.neg(mat_trace.go(rest, 1n+col))),
          B.Q.neg_add(V.qvec_at(row, col), mat_trace.go(rest, 1n+col))))

def mat_trace_neg(+A: V.QMat()) -> B.Q.eq(mat_trace(mat_neg(A)), B.Q.neg(mat_trace(A))):
  mat_trace_go_neg(A, 0n)

def qvec_at_tail(+v: V.QVec(), +k: Nat) -> {V.qvec_at(V.qvec_tail(v), k) == V.qvec_at(v, 1n+k) : B.Q}:
  match v:
    case Nil{}: {==}
    case Con{_, _}: {==}

def mat_trace_drop_col0(+M: V.QMat(), +k: Nat) -> {mat_trace.go(V.mat_drop_col0(M), k) == mat_trace.go(M, 1n+k) : B.Q}:
  match M:
    case Nil{}: {==}
    case Con{+row, rest}:
      Equal.trans(B.Q,
        B.Q.add(V.qvec_at(V.qvec_tail(row), k), mat_trace.go(V.mat_drop_col0(rest), 1n+k)),
        B.Q.add(V.qvec_at(row, 1n+k), mat_trace.go(V.mat_drop_col0(rest), 1n+k)),
        B.Q.add(V.qvec_at(row, 1n+k), mat_trace.go(rest, 1n+(1n+k))),
        Equal.cong(B.Q, B.Q, t => B.Q.add(t, mat_trace.go(V.mat_drop_col0(rest), 1n+k)),
          V.qvec_at(V.qvec_tail(row), k), V.qvec_at(row, 1n+k), qvec_at_tail(row, k)),
        Equal.cong(B.Q, B.Q, t => B.Q.add(V.qvec_at(row, 1n+k), t),
          mat_trace.go(V.mat_drop_col0(rest), 1n+k), mat_trace.go(rest, 1n+(1n+k)), mat_trace_drop_col0(rest, 1n+k)))

# Direct structural trace invariance under transpose: `tr(M^T) == tr(M)`.
def mat_trace_transpose_eq(+n: Nat, +M: V.QMat(), h: mat_shape(n, n, M)) ->
  {mat_trace(mat_transpose(n, M)) == mat_trace(M) : B.Q}:
  match n M h:
    case 0n Nil{} _: {==}
    case 0n Con{_, rest} B.AndIntro{h0, _}:
      B.Empty.elim({B.Q.zero() == mat_trace(M) : B.Q}, N.nat_succ_ne_zero(V.list_len(V.QVec(), rest), h0))
    case 1n+m Nil{} B.AndIntro{h0, _}:
      B.Empty.elim({mat_trace(mat_transpose(1n+m, Nil{})) == B.Q.zero() : B.Q}, N.nat_zero_ne_succ(m, h0))
    case 1n+m Con{Nil{}, +rest} B.AndIntro{_, B.AndIntro{h0, _}}:
      B.Empty.elim({mat_trace(mat_transpose(1n+m, Con{Nil{}, rest})) == mat_trace(Con{Nil{}, rest}) : B.Q}, N.nat_zero_ne_succ(m, h0))
    case 1n+m Con{Con{+x, +xs}, +rest} B.AndIntro{hl, B.AndIntro{_, hrest}}:
      +hrest_shape = {B.AndIntro{
        Equal.trans(Nat, V.list_len(V.QVec(), V.mat_drop_col0(rest)), V.list_len(V.QVec(), rest), m,
          V.mat_drop_col0_len(rest), N.nat_succ_inj(V.list_len(V.QVec(), rest), m, hl)),
        V.mat_drop_col0_all_len(m, rest, hrest)} : mat_shape(m, m, V.mat_drop_col0(rest))}
      +ht12 = Equal.trans(B.Q,
        mat_trace.go(mat_transpose(m, Con{xs, V.mat_drop_col0(rest)}), 1n),
        mat_trace(V.mat_drop_col0(mat_transpose(m, Con{xs, V.mat_drop_col0(rest)}))),
        mat_trace(mat_transpose(m, V.mat_drop_col0(rest))),
        Equal.sym(B.Q, mat_trace.go(V.mat_drop_col0(mat_transpose(m, Con{xs, V.mat_drop_col0(rest)})), 0n),
          mat_trace.go(mat_transpose(m, Con{xs, V.mat_drop_col0(rest)}), 1n),
          mat_trace_drop_col0(mat_transpose(m, Con{xs, V.mat_drop_col0(rest)}), 0n)),
        Equal.cong(V.QMat(), B.Q, mat_trace, V.mat_drop_col0(mat_transpose(m, Con{xs, V.mat_drop_col0(rest)})),
          mat_transpose(m, V.mat_drop_col0(rest)), mat_drop_col0_transpose_cons(m, xs, V.mat_drop_col0(rest))))
      +ht34 = Equal.trans(B.Q, mat_trace(mat_transpose(m, V.mat_drop_col0(rest))),
        mat_trace(V.mat_drop_col0(rest)), mat_trace.go(rest, 1n),
        mat_trace_transpose_eq(m, V.mat_drop_col0(rest), hrest_shape), mat_trace_drop_col0(rest, 0n))
      Equal.cong(B.Q, B.Q, t => B.Q.add(x, t),
        mat_trace.go(mat_transpose(m, Con{xs, V.mat_drop_col0(rest)}), 1n), mat_trace.go(rest, 1n),
        Equal.trans(B.Q, mat_trace.go(mat_transpose(m, Con{xs, V.mat_drop_col0(rest)}), 1n),
          mat_trace(mat_transpose(m, V.mat_drop_col0(rest))), mat_trace.go(rest, 1n), ht12, ht34))

def mat_trace_transpose(+n: Nat, +M: V.QMat(), h: mat_shape(n, n, M)) ->
  B.Q.eq(mat_trace(mat_transpose(n, M)), mat_trace(M)):
  B.Eq.subst(B.Q, t => B.Q.eq(t, mat_trace(M)), mat_trace(M), mat_trace(mat_transpose(n, M)),
    Equal.sym(B.Q, mat_trace(mat_transpose(n, M)), mat_trace(M), mat_trace_transpose_eq(n, M, h)),
    B.Q.eq_refl(mat_trace(M)))

# Every skew-symmetric square matrix has trace 0.
def mat_skew_trace_zero(+n: Nat, +A: V.QMat(), +ha: mat_shape(n, n, A), +hskew: mat_is_skew(n, A)) ->
  B.Q.eq(mat_trace(A), B.Q.zero()):
  +heq = B.Q.eq_trans(mat_trace(A), mat_trace(mat_transpose(n, A)), B.Q.neg(mat_trace(A)),
    B.Q.eq_sym(mat_trace(mat_transpose(n, A)), mat_trace(A), mat_trace_transpose(n, A, ha)),
    B.Q.eq_trans(mat_trace(mat_transpose(n, A)), mat_trace(mat_neg(A)), B.Q.neg(mat_trace(A)),
      mat_trace_congr(mat_transpose(n, A), mat_neg(A), hskew), mat_trace_neg(A)))
  V.q_eq_neg_imp_zero(mat_trace(A), heq)

# --- 5. Frobenius Inner Product (`mat_inner`) via Flattened Rows ---

# Row-wise Frobenius sum of dot products.
def mat_dot(A: V.QMat(), B: V.QMat()) -> B.Q:
  match A B:
    case Nil{} _: B.Q.zero()
    case Con{_, _} Nil{}: B.Q.zero()
    case Con{r1, t1} Con{r2, t2}: B.Q.add(V.qdot(r1, r2), mat_dot(t1, t2))

def mat_trace_mul_t_shift(+X: V.QMat(), +y0: V.QVec(), +ys: V.QMat(), +k: Nat) ->
  {mat_trace.go(mat_mul_t(X, Con{y0, ys}), 1n+k) == mat_trace.go(mat_mul_t(X, ys), k) : B.Q}:
  match X:
    case Nil{}: {==}
    case Con{+x, rest}:
      Equal.cong(B.Q, B.Q, t => B.Q.add(V.qvec_at(mat_mul_row(x, ys), k), t),
        mat_trace.go(mat_mul_t(rest, Con{y0, ys}), 1n+(1n+k)),
        mat_trace.go(mat_mul_t(rest, ys), 1n+k),
        mat_trace_mul_t_shift(rest, y0, ys, 1n+k))

def mat_trace_mul_t_eq_mat_dot(+X: V.QMat(), +Y: V.QMat(),
  hlen: {V.list_len(V.QVec(), X) == V.list_len(V.QVec(), Y) : Nat}) ->
  {mat_trace(mat_mul_t(X, Y)) == mat_dot(X, Y) : B.Q}:
  match X Y hlen:
    case Nil{} Nil{} _: {==}
    case Nil{} Con{_, yt} h0: B.Empty.elim({B.Q.zero() == B.Q.zero() : B.Q}, N.nat_zero_ne_succ(V.list_len(V.QVec(), yt), h0))
    case Con{_, xt} Nil{} h0:
      B.Empty.elim({mat_trace(mat_mul_t(X, Nil{})) == B.Q.zero() : B.Q}, N.nat_succ_ne_zero(V.list_len(V.QVec(), xt), h0))
    case Con{+x0, +xs} Con{+y0, +ys} h1:
      Equal.cong(B.Q, B.Q, t => B.Q.add(V.qdot(x0, y0), t),
        mat_trace.go(mat_mul_t(xs, Con{y0, ys}), 1n), mat_dot(xs, ys),
        Equal.trans(B.Q, mat_trace.go(mat_mul_t(xs, Con{y0, ys}), 1n), mat_trace(mat_mul_t(xs, ys)), mat_dot(xs, ys),
          mat_trace_mul_t_shift(xs, y0, ys, 0n),
          mat_trace_mul_t_eq_mat_dot(xs, ys, N.nat_succ_inj(V.list_len(V.QVec(), xs), V.list_len(V.QVec(), ys), h1))))

def mat_dot_col_zero(+A: V.QMat(), +B: V.QMat(), ha: V.AllLen(0n, A)) -> B.Q.eq(mat_dot(A, B), B.Q.zero()):
  match A B ha:
    case Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case Con{_, _} Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Con{Nil{}, +ta} Con{_, +tb} B.AndIntro{_, hta}:
      B.Q.eq_trans(B.Q.add(B.Q.zero(), mat_dot(ta, tb)), mat_dot(ta, tb), B.Q.zero(),
        B.Q.add_zero_l(mat_dot(ta, tb)), mat_dot_col_zero(ta, tb, hta))
    case Con{Con{+x, +xs}, +ta} Con{+r2, +tb} B.AndIntro{h0, _}:
      B.Empty.elim(B.Q.eq(B.Q.add(V.qdot(Con{x, xs}, r2), mat_dot(ta, tb)), B.Q.zero()), N.nat_succ_ne_zero(V.qvec_len(xs), h0))

def mat_dot_split_col0(+c1: Nat, +A: V.QMat(), +B: V.QMat(),
  hlen: {V.list_len(V.QVec(), A) == V.list_len(V.QVec(), B) : Nat},
  ha: V.AllLen(1n+c1, A), hb: V.AllLen(1n+c1, B)) ->
  B.Q.eq(mat_dot(A, B),
         B.Q.add(V.qdot(V.mat_col0(A), V.mat_col0(B)), mat_dot(V.mat_drop_col0(A), V.mat_drop_col0(B)))):
  match A B hlen ha hb:
    case Nil{} Nil{} _ _ _:
      B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case Nil{} Con{_, bt} h0 _ _:
      B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.add(B.Q.zero(), B.Q.zero())), N.nat_zero_ne_succ(V.list_len(V.QVec(), bt), h0))
    case Con{_, at} Nil{} h0 _ _:
      B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.add(B.Q.zero(), B.Q.zero())), N.nat_succ_ne_zero(V.list_len(V.QVec(), at), h0))
    case Con{Nil{}, +ta} Con{+r2, +tb} _ B.AndIntro{h0, _} _:
      B.Empty.elim(B.Q.eq(B.Q.add(V.qdot(Nil{}, r2), mat_dot(ta, tb)),
        B.Q.add(V.qdot(V.mat_col0(Con{Nil{}, ta}), V.mat_col0(Con{r2, tb})),
          mat_dot(V.mat_drop_col0(Con{Nil{}, ta}), V.mat_drop_col0(Con{r2, tb})))), N.nat_zero_ne_succ(c1, h0))
    case Con{Con{+x, +xs}, +ta} Con{Nil{}, +tb} _ _ B.AndIntro{h0, _}:
      B.Empty.elim(B.Q.eq(B.Q.add(V.qdot(Con{x, xs}, Nil{}), mat_dot(ta, tb)),
        B.Q.add(V.qdot(V.mat_col0(Con{Con{x, xs}, ta}), V.mat_col0(Con{Nil{}, tb})),
          mat_dot(V.mat_drop_col0(Con{Con{x, xs}, ta}), V.mat_drop_col0(Con{Nil{}, tb})))), N.nat_zero_ne_succ(c1, h0))
    case Con{Con{+x, +xs}, +ta} Con{Con{+y, +ys}, +tb} h1 B.AndIntro{_, hta} B.AndIntro{_, htb}:
      +ih = mat_dot_split_col0(c1, ta, tb, N.nat_succ_inj(V.list_len(V.QVec(), ta), V.list_len(V.QVec(), tb), h1), hta, htb)
      B.Q.eq_trans(
        B.Q.add(B.Q.add(B.Q.mul(x, y), V.qdot(xs, ys)), mat_dot(ta, tb)),
        B.Q.add(B.Q.add(B.Q.mul(x, y), V.qdot(xs, ys)),
          B.Q.add(V.qdot(V.mat_col0(ta), V.mat_col0(tb)), mat_dot(V.mat_drop_col0(ta), V.mat_drop_col0(tb)))),
        B.Q.add(B.Q.add(B.Q.mul(x, y), V.qdot(V.mat_col0(ta), V.mat_col0(tb))),
          B.Q.add(V.qdot(xs, ys), mat_dot(V.mat_drop_col0(ta), V.mat_drop_col0(tb)))),
        B.Q.add_congr(B.Q.add(B.Q.mul(x, y), V.qdot(xs, ys)), B.Q.add(B.Q.mul(x, y), V.qdot(xs, ys)),
          mat_dot(ta, tb), B.Q.add(V.qdot(V.mat_col0(ta), V.mat_col0(tb)), mat_dot(V.mat_drop_col0(ta), V.mat_drop_col0(tb))),
          B.Q.eq_refl(B.Q.add(B.Q.mul(x, y), V.qdot(xs, ys))), ih),
        B.Q.add4(B.Q.mul(x, y), V.qdot(xs, ys), V.qdot(V.mat_col0(ta), V.mat_col0(tb)), mat_dot(V.mat_drop_col0(ta), V.mat_drop_col0(tb))))

def mat_dot_transpose(+c: Nat, +A: V.QMat(), +B: V.QMat(),
  +hlen: {V.list_len(V.QVec(), A) == V.list_len(V.QVec(), B) : Nat},
  ha: V.AllLen(c, A), hb: V.AllLen(c, B)) ->
  B.Q.eq(mat_dot(mat_transpose(c, A), mat_transpose(c, B)), mat_dot(A, B)):
  match c ha hb:
    case 0n ha0 _: B.Q.eq_sym(mat_dot(A, B), B.Q.zero(), mat_dot_col_zero(A, B, ha0))
    case 1n+c1 +ha1 +hb1:
      +hdlen = Equal.trans(Nat, V.list_len(V.QVec(), V.mat_drop_col0(A)), V.list_len(V.QVec(), A),
        V.list_len(V.QVec(), V.mat_drop_col0(B)), V.mat_drop_col0_len(A),
        Equal.trans(Nat, V.list_len(V.QVec(), A), V.list_len(V.QVec(), B), V.list_len(V.QVec(), V.mat_drop_col0(B)),
          hlen, Equal.sym(Nat, V.list_len(V.QVec(), V.mat_drop_col0(B)), V.list_len(V.QVec(), B), V.mat_drop_col0_len(B))))
      +ih = mat_dot_transpose(c1, V.mat_drop_col0(A), V.mat_drop_col0(B), hdlen,
        V.mat_drop_col0_all_len(c1, A, ha1), V.mat_drop_col0_all_len(c1, B, hb1))
      B.Q.eq_trans(
        B.Q.add(V.qdot(V.mat_col0(A), V.mat_col0(B)),
          mat_dot(mat_transpose(c1, V.mat_drop_col0(A)), mat_transpose(c1, V.mat_drop_col0(B)))),
        B.Q.add(V.qdot(V.mat_col0(A), V.mat_col0(B)), mat_dot(V.mat_drop_col0(A), V.mat_drop_col0(B))), mat_dot(A, B),
        B.Q.add_congr(V.qdot(V.mat_col0(A), V.mat_col0(B)), V.qdot(V.mat_col0(A), V.mat_col0(B)),
          mat_dot(mat_transpose(c1, V.mat_drop_col0(A)), mat_transpose(c1, V.mat_drop_col0(B))),
          mat_dot(V.mat_drop_col0(A), V.mat_drop_col0(B)), B.Q.eq_refl(V.qdot(V.mat_col0(A), V.mat_col0(B))), ih),
        B.Q.eq_sym(mat_dot(A, B),
          B.Q.add(V.qdot(V.mat_col0(A), V.mat_col0(B)), mat_dot(V.mat_drop_col0(A), V.mat_drop_col0(B))),
          mat_dot_split_col0(c1, A, B, hlen, ha1, hb1)))

def mat_dot_eq_qdot_flatten(+c: Nat, +A: V.QMat(), +B: V.QMat(),
  hlen: {V.list_len(V.QVec(), A) == V.list_len(V.QVec(), B) : Nat},
  ha: V.AllLen(c, A), hb: V.AllLen(c, B)) ->
  B.Q.eq(mat_dot(A, B), V.qdot(mat_flatten(A), mat_flatten(B))):
  match A B hlen ha hb:
    case Nil{} Nil{} _ _ _: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{_, bt} h0 _ _:
      B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.zero()), N.nat_zero_ne_succ(V.list_len(V.QVec(), bt), h0))
    case Con{_, at} Nil{} h0 _ _:
      B.Empty.elim(B.Q.eq(B.Q.zero(), V.qdot(mat_flatten(A), Nil{})), N.nat_succ_ne_zero(V.list_len(V.QVec(), at), h0))
    case Con{+r1, +ta} Con{+r2, +tb} h1 B.AndIntro{hr1, hta} B.AndIntro{hr2, htb}:
      +hr_eq = Equal.trans(Nat, V.qvec_len(r1), c, V.qvec_len(r2), hr1, Equal.sym(Nat, V.qvec_len(r2), c, hr2))
      +ih = mat_dot_eq_qdot_flatten(c, ta, tb, N.nat_succ_inj(V.list_len(V.QVec(), ta), V.list_len(V.QVec(), tb), h1), hta, htb)
      B.Q.eq_trans(
        B.Q.add(V.qdot(r1, r2), mat_dot(ta, tb)),
        B.Q.add(V.qdot(r1, r2), V.qdot(mat_flatten(ta), mat_flatten(tb))),
        V.qdot(V.list_append(B.Q, r1, mat_flatten(ta)), V.list_append(B.Q, r2, mat_flatten(tb))),
        B.Q.add_congr(V.qdot(r1, r2), V.qdot(r1, r2), mat_dot(ta, tb), V.qdot(mat_flatten(ta), mat_flatten(tb)),
          B.Q.eq_refl(V.qdot(r1, r2)), ih),
        B.Q.eq_sym(V.qdot(V.list_append(B.Q, r1, mat_flatten(ta)), V.list_append(B.Q, r2, mat_flatten(tb))),
          B.Q.add(V.qdot(r1, r2), V.qdot(mat_flatten(ta), mat_flatten(tb))),
          V.qdot_append(r1, mat_flatten(ta), r2, mat_flatten(tb), hr_eq)))

# Key bridge: Frobenius inner product `tr(A^T B)` equals vector dot product on flattened rows!
def mat_inner_eq_qdot_flatten(+n: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: mat_shape(n, n, A), +hb: mat_shape(n, n, B)) ->
  B.Q.eq(mat_inner(n, A, B), V.qdot(mat_flatten(A), mat_flatten(B))):
  match ha hb:
    case B.AndIntro{hra, +hca} B.AndIntro{hrb, +hcb}:
      +hlen_ab = Equal.trans(Nat, V.list_len(V.QVec(), A), n, V.list_len(V.QVec(), B),
        hra, Equal.sym(Nat, V.list_len(V.QVec(), B), n, hrb))
      +hlen_t = Equal.trans(Nat, V.list_len(V.QVec(), mat_transpose(n, A)), n,
        V.list_len(V.QVec(), mat_transpose(n, B)),
        mat_transpose_rows(n, A), Equal.sym(Nat, V.list_len(V.QVec(), mat_transpose(n, B)), n, mat_transpose_rows(n, B)))
      +h1 = mat_trace_mul_t_eq_mat_dot(mat_transpose(n, A), mat_transpose(n, B), hlen_t)
      +h2 = mat_dot_transpose(n, A, B, hlen_ab, hca, hcb)
      +h3 = mat_dot_eq_qdot_flatten(n, A, B, hlen_ab, hca, hcb)
      B.Eq.subst(B.Q, t => B.Q.eq(t, V.qdot(mat_flatten(A), mat_flatten(B))),
        mat_dot(mat_transpose(n, A), mat_transpose(n, B)), mat_inner(n, A, B),
        Equal.sym(B.Q, mat_inner(n, A, B), mat_dot(mat_transpose(n, A), mat_transpose(n, B)), h1),
        B.Q.eq_trans(mat_dot(mat_transpose(n, A), mat_transpose(n, B)), mat_dot(A, B),
          V.qdot(mat_flatten(A), mat_flatten(B)), h2, h3))

# Symmetry of Frobenius inner product: `<A, B>_F == <B, A>_F`.
def mat_inner_sym(+n: Nat, +A: V.QMat(), +B: V.QMat(),
  +ha: mat_shape(n, n, A), +hb: mat_shape(n, n, B)) ->
  B.Q.eq(mat_inner(n, A, B), mat_inner(n, B, A)):
  B.Q.eq_trans(mat_inner(n, A, B), V.qdot(mat_flatten(A), mat_flatten(B)), mat_inner(n, B, A),
    mat_inner_eq_qdot_flatten(n, A, B, ha, hb),
    B.Q.eq_trans(V.qdot(mat_flatten(A), mat_flatten(B)), V.qdot(mat_flatten(B), mat_flatten(A)), mat_inner(n, B, A),
      V.qdot_comm(mat_flatten(A), mat_flatten(B)),
      B.Q.eq_sym(mat_inner(n, B, A), V.qdot(mat_flatten(B), mat_flatten(A)),
        mat_inner_eq_qdot_flatten(n, B, A, hb, ha))))

# Nonnegativity of Frobenius inner product: `<A, A>_F >= 0` via `V.qdot_self_nonneg`.
def mat_inner_self_nonneg(+n: Nat, +A: V.QMat(), +ha: mat_shape(n, n, A)) ->
  B.Q.nonneg(mat_inner(n, A, A)):
  B.Q.le_rw(B.Q.zero(), B.Q.zero(), V.qdot(mat_flatten(A), mat_flatten(A)), mat_inner(n, A, A),
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(mat_inner(n, A, A), V.qdot(mat_flatten(A), mat_flatten(A)), mat_inner_eq_qdot_flatten(n, A, A, ha, ha)),
    V.qdot_self_nonneg(mat_flatten(A)))

def all_zero_append_split.lift(+x: B.Q, +xs: V.QVec(), +ys: V.QVec(),
  hx: B.Q.eq(x, B.Q.zero()), r: B.PAnd<&2, &2, V.AllZero(xs), V.AllZero(ys)>) ->
  B.PAnd<&2, &2, V.AllZero(Con{x, xs}), V.AllZero(ys)>:
  match r:
    case B.AndIntro{h1, h2}: B.AndIntro{B.AndIntro{hx, h1}, h2}

def all_zero_append_split(+xs: V.QVec(), +ys: V.QVec(),
  hz: V.AllZero(V.list_append(B.Q, xs, ys))) -> B.PAnd<&2, &2, V.AllZero(xs), V.AllZero(ys)>:
  match xs hz:
    case Nil{} hy: B.AndIntro{Unit{}, hy}
    case Con{+x, rest} B.AndIntro{hx, hr}:
      all_zero_append_split.lift(x, rest, ys, hx, all_zero_append_split(rest, ys, hr))

def mat_all_zero_of_flatten(+M: V.QMat(), hz: V.AllZero(mat_flatten(M))) -> mat_all_zero(M):
  match M hz:
    case Nil{} _: Unit{}
    case Con{+row, rest} h1:
      +sp = all_zero_append_split(row, mat_flatten(rest), h1)
      B.AndIntro{B.PAnd.fst(&2, &2, V.AllZero(row), V.AllZero(mat_flatten(rest)), sp),
        mat_all_zero_of_flatten(rest, B.PAnd.snd(&2, &2, V.AllZero(row), V.AllZero(mat_flatten(rest)), sp))}

# Positive-definiteness (entrywise): `<A, A>_F == 0` implies every entry of `A` is `0`.
def mat_inner_self_zero_imp_all_zero(+n: Nat, +A: V.QMat(), +ha: mat_shape(n, n, A),
  +h: B.Q.eq(mat_inner(n, A, A), B.Q.zero())) -> mat_all_zero(A):
  +hdot0 = B.Q.eq_trans(V.qdot(mat_flatten(A), mat_flatten(A)), mat_inner(n, A, A), B.Q.zero(),
    B.Q.eq_sym(mat_inner(n, A, A), V.qdot(mat_flatten(A), mat_flatten(A)), mat_inner_eq_qdot_flatten(n, A, A, ha, ha)), h)
  mat_all_zero_of_flatten(A, V.qdot_self_zero_imp_all_zero(mat_flatten(A), hdot0))

# Positive-definiteness (matrix equality): `<A, A>_F == 0` implies `A == 0_{n x n}`.
def mat_inner_self_zero_imp_zero(+n: Nat, +A: V.QMat(), +ha: mat_shape(n, n, A),
  +h: B.Q.eq(mat_inner(n, A, A), B.Q.zero())) -> mat_eq(A, mat_zero(n, n)):
  mat_all_zero_imp_eq_zero(n, n, A, ha, mat_inner_self_zero_imp_all_zero(n, A, ha, h))

# Strict positivity for any matrix with a nonzero entry.
def mat_inner_self_pos_of_nonzero(+n: Nat, +A: V.QMat(), +ha: mat_shape(n, n, A),
  hnz: V.HasNonZero(mat_flatten(A))) -> B.Q.pos(mat_inner(n, A, A)):
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(), V.qdot(mat_flatten(A), mat_flatten(A)), mat_inner(n, A, A),
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(mat_inner(n, A, A), V.qdot(mat_flatten(A), mat_flatten(A)), mat_inner_eq_qdot_flatten(n, A, A, ha, ha)),
    V.qdot_self_pos_of_has_nonzero(mat_flatten(A), hnz))

# --- 6. Odd-Dimension `A^2 = -I` Determinant Obstruction & 2x2 Witness ---

def q_neg_one_sq() -> B.Q.eq(B.Q.mul(B.Q.neg_one(), B.Q.neg_one()), B.Q.one()):
  {==}

def q_neg_one_pow_double(+k: Nat) -> B.Q.eq(B.Q.pow(B.Q.neg_one(), Nat.add(k, k)), B.Q.one()):
  match k:
    case 0n: B.Q.eq_refl(B.Q.one())
    case 1n+k1:
      +hidx = Equal.cong(Nat, Nat, t => 1n+t, Nat.add(k1, 1n+k1), 1n+Nat.add(k1, k1), N.nat_add_succ_r(k1, k1))
      +hstep = B.Q.eq_trans(
        B.Q.mul(B.Q.neg_one(), B.Q.mul(B.Q.neg_one(), B.Q.pow(B.Q.neg_one(), Nat.add(k1, k1)))),
        B.Q.mul(B.Q.mul(B.Q.neg_one(), B.Q.neg_one()), B.Q.pow(B.Q.neg_one(), Nat.add(k1, k1))), B.Q.one(),
        B.Q.eq_sym(B.Q.mul(B.Q.mul(B.Q.neg_one(), B.Q.neg_one()), B.Q.pow(B.Q.neg_one(), Nat.add(k1, k1))),
          B.Q.mul(B.Q.neg_one(), B.Q.mul(B.Q.neg_one(), B.Q.pow(B.Q.neg_one(), Nat.add(k1, k1)))),
          B.Q.mul_assoc(B.Q.neg_one(), B.Q.neg_one(), B.Q.pow(B.Q.neg_one(), Nat.add(k1, k1)))),
        B.Q.eq_trans(B.Q.mul(B.Q.mul(B.Q.neg_one(), B.Q.neg_one()), B.Q.pow(B.Q.neg_one(), Nat.add(k1, k1))),
          B.Q.mul(B.Q.one(), B.Q.one()), B.Q.one(),
          B.Q.mul_congr(B.Q.mul(B.Q.neg_one(), B.Q.neg_one()), B.Q.one(),
            B.Q.pow(B.Q.neg_one(), Nat.add(k1, k1)), B.Q.one(), q_neg_one_sq(), q_neg_one_pow_double(k1)),
          B.Q.mul_one_l(B.Q.one())))
      B.Eq.subst(B.Q, t => B.Q.eq(t, B.Q.one()),
        B.Q.pow(B.Q.neg_one(), 2n+Nat.add(k1, k1)), B.Q.pow(B.Q.neg_one(), Nat.add(1n+k1, 1n+k1)),
        Equal.sym(B.Q, B.Q.pow(B.Q.neg_one(), Nat.add(1n+k1, 1n+k1)), B.Q.pow(B.Q.neg_one(), 2n+Nat.add(k1, k1)),
          Equal.cong(Nat, B.Q, m => B.Q.pow(B.Q.neg_one(), m), Nat.add(1n+k1, 1n+k1), 2n+Nat.add(k1, k1), hidx)), hstep)

def q_neg_one_pow_odd(+k: Nat) -> B.Q.eq(B.Q.pow(B.Q.neg_one(), 1n+N.nat_mul(2n, k)), B.Q.neg_one()):
  +h2k = Equal.cong(Nat, Nat, t => Nat.add(k, t), Nat.add(k, 0n), k, N.nat_add_zero_r(k))
  +heven = B.Eq.subst(B.Q, t => B.Q.eq(t, B.Q.one()),
    B.Q.pow(B.Q.neg_one(), Nat.add(k, k)), B.Q.pow(B.Q.neg_one(), N.nat_mul(2n, k)),
    Equal.sym(B.Q, B.Q.pow(B.Q.neg_one(), N.nat_mul(2n, k)), B.Q.pow(B.Q.neg_one(), Nat.add(k, k)),
      Equal.cong(Nat, B.Q, m => B.Q.pow(B.Q.neg_one(), m), N.nat_mul(2n, k), Nat.add(k, k), h2k)),
    q_neg_one_pow_double(k))
  B.Q.eq_trans(B.Q.mul(B.Q.neg_one(), B.Q.pow(B.Q.neg_one(), N.nat_mul(2n, k))),
    B.Q.mul(B.Q.neg_one(), B.Q.one()), B.Q.neg_one(),
    B.Q.mul_congr_r(B.Q.neg_one(), B.Q.pow(B.Q.neg_one(), N.nat_mul(2n, k)), B.Q.one(), heven),
    B.Q.mul_one_r(B.Q.neg_one()))

# Determinant obstruction for odd-dimensional rational matrices with `A^2 = -I`:
# Since `det(A)^2 = det(-I_{2k+1}) = (-1)^{2k+1} = -1`, while `d^2 >= 0` and `-1 < 0`
# over Q, no rational determinant `d` can satisfy `d^2 == -1`.
def mat_odd_sq_neg_id_det_impossible(+d: B.Q, h: B.Q.eq(B.Q.sq(d), B.Q.neg_one())) -> Empty:
  +hneg = B.Q.lt_of_dec(B.Q.neg_one(), B.Q.zero(), {==})
  +hle = B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.sq(d), B.Q.neg_one(),
    B.Q.eq_refl(B.Q.zero()), h, B.Q.sq_nonneg(d))
  B.Q.lt_not_le(B.Q.neg_one(), B.Q.zero(), hneg, hle)

def mat_odd_det_pow_impossible(+k: Nat, +d: B.Q,
  h: B.Q.eq(B.Q.sq(d), B.Q.pow(B.Q.neg_one(), 1n+N.nat_mul(2n, k)))) -> Empty:
  mat_odd_sq_neg_id_det_impossible(d,
    B.Q.eq_trans(B.Q.sq(d), B.Q.pow(B.Q.neg_one(), 1n+N.nat_mul(2n, k)), B.Q.neg_one(), h, q_neg_one_pow_odd(k)))

# Concrete 2x2 skew-orthogonal witness `J2 = [[0, -1], [1, 0]]`:
# verifies `J2^T = -J2`, `J2^2 = -I_2`, and `<J2, J2>_F = 2`.
def mat_J2() -> V.QMat():
  Con{Con{B.Q.zero(), Con{B.Q.neg_one(), Nil{}}}, Con{Con{B.Q.one(), Con{B.Q.zero(), Nil{}}}, Nil{}}}

def mat_J2_shape() -> mat_shape(2n, 2n, mat_J2()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}}

def mat_J2_skew() -> mat_is_skew(2n, mat_J2()):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}, B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}, Unit{}}}

def mat_J2_sq_neg_id() -> mat_eq(mat_mul(2n, mat_J2(), mat_J2()), mat_neg(mat_id(2n))):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}, B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}, Unit{}}}

def mat_J2_inner_self() -> B.Q.eq(mat_inner(2n, mat_J2(), mat_J2()), B.Q.two()): {==}
