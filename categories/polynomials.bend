import Base
import ./rationals.bend as B

# ============================================================================
# Theory of N — Reflective Polynomial, Ideal-Membership & Farkas Soundness
# (`n/ring.bend`)
#
# Zero axioms, zero `?TODO`, zero `@unsafe`, mandatory termination.
# Proves ONCE the complete soundness of:
#   1. `Ring.eval_norm`  — canonical polynomial normalization over `Q`
#   2. `Ring.q_eq`       — pure rational polynomial ring identity
#   3. `Ring.q_eq_ideal` — polynomial ideal membership `e1 - e2 = Σ c_i (a_i - b_i)`
#   4. `Ring.q_le_farkas`— Positivstellensatz / Farkas `lhs ≤ rhs`
#   5. `Ring.q_lt_farkas`— strict Farkas `lhs < rhs`
#   6. `Ring.q_refute`   — strict Farkas contradiction `0 = strict + nonneg + eq -> Empty`
#   7. `Ring.h_eq`       — 4D Hurwitz Quaternion equality lifting
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Decidable `U32` Equality Soundness from `U32.cmp`
# ----------------------------------------------------------------------------

def Cmp.is_eq_type(c: Cmp) -> Type:
  match c:
    case LT{}:
      Empty
    case EQ{}:
      Unit
    case GT{}:
      Empty

def Cmp.lt_ne_eq(h: {LT{} == EQ{} : Cmp}) -> Empty:
  %Equal.sym(Cmp, LT{}, EQ{}, h) : Cmp.is_eq_type(_)
  Unit{}

def Cmp.gt_ne_eq(h: {GT{} == EQ{} : Cmp}) -> Empty:
  %Equal.sym(Cmp, GT{}, EQ{}, h) : Cmp.is_eq_type(_)
  Unit{}

def Bool.cmp_eq(a: Bool, b: Bool, h: {Bool.cmp(a, b) == EQ{} : Cmp}) -> {a == b : Bool}:
  match a b h:
    case False{} False{} _:
      {==}
    case False{} True{} h:
      B.Empty.elim({False{} == True{} : Bool}, Cmp.lt_ne_eq(h))
    case True{} False{} h:
      B.Empty.elim({True{} == False{} : Bool}, Cmp.gt_ne_eq(h))
    case True{} True{} _:
      {==}

def Word.cmp_fin_eq(+ab: Bool, +bb: Bool, t: Cmp, h: {Word.cmp.fin(ab, bb, t) == EQ{} : Cmp}) -> B.PAnd<&2, &2, {t == EQ{} : Cmp}, {Bool.cmp(ab, bb) == EQ{} : Cmp}>:
  match t h:
    case LT{} h:
      B.Empty.elim(B.PAnd<&2, &2, {LT{} == EQ{} : Cmp}, {Bool.cmp(ab, bb) == EQ{} : Cmp}>, Cmp.lt_ne_eq(h))
    case EQ{} h:
      B.AndIntro{{==}, h}
    case GT{} h:
      B.Empty.elim(B.PAnd<&2, &2, {GT{} == EQ{} : Cmp}, {Bool.cmp(ab, bb) == EQ{} : Cmp}>, Cmp.gt_ne_eq(h))

def Word.wcon_cong(-p: Nat, -ab: Bool, -bb: Bool, -at: Word(p), -bt: Word(p), hb: {ab == bb : Bool}, ht: {at == bt : Word(p)}) -> {WCon{ab, at} == WCon{bb, bt} : Word(1n+p)}:
  %hb : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
  %ht : {WCon{ab, at} == WCon{ab, _} : Word(1n+p)}
  {==}

def Word.cmp_eq.unpack(p: Nat, +ab: Bool, +at: Word(p), +bb: Bool, +bt: Word(p), pr: B.PAnd<&2, &2, {Word.cmp(p, at, bt) == EQ{} : Cmp}, {Bool.cmp(ab, bb) == EQ{} : Cmp}>, ht: {Word.cmp(p, at, bt) == EQ{} : Cmp} -> {at == bt : Word(p)}) -> {WCon{ab, at} == WCon{bb, bt} : Word(1n+p)}:
  B.AndIntro{heqt, heqb} = pr
  Word.wcon_cong(p, ab, bb, at, bt, Bool.cmp_eq(ab, bb, heqb), ht(heqt))

def Word.cmp_eq(+n: Nat, a: Word(n), b: Word(n), h: {Word.cmp(n, a, b) == EQ{} : Cmp}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b h:
        case WNil{} WNil{} _:
          {==}
    case 1n+p:
      match a b h:
        case WCon{+ab, +at} WCon{+bb, +bt} h:
          Word.cmp_eq.unpack(p, ab, at, bb, bt, Word.cmp_fin_eq(ab, bb, Word.cmp(p, at, bt), h), heq => Word.cmp_eq(p, at, bt, heq))

def U32.cmp_eq(a: U32, b: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {a == b : U32}:
  match a b h:
    case U32{x} U32{y} h:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, Word.cmp_eq(32n, x, y, h))

# ----------------------------------------------------------------------------
# 2. Reflected Rational Expression Syntax (`QExpr`), Environment (`QEnv()`), Evaluator
# ----------------------------------------------------------------------------

type QExpr is Data:
  QC{c: B.Q}
  QV{v: U32}
  QAdd{a: QExpr, b: QExpr}
  QSub{a: QExpr, b: QExpr}
  QNeg{a: QExpr}
  QMul{a: QExpr, b: QExpr}

def QExpr.c(c: B.Q) -> QExpr: QC{c}
def QExpr.v(v: U32) -> QExpr: QV{v}
def QExpr.add(a: QExpr, b: QExpr) -> QExpr: QAdd{a, b}
def QExpr.sub(a: QExpr, b: QExpr) -> QExpr: QSub{a, b}
def QExpr.neg(a: QExpr) -> QExpr: QNeg{a}
def QExpr.mul(a: QExpr, b: QExpr) -> QExpr: QMul{a, b}
def QExpr.sq(+a: QExpr) -> QExpr: QMul{a, a}

def QEnv() -> Data:
  List<&2, B.Q>

def QEnv.get_pick(x: B.Q, rec: B.Q, eq: Bool) -> B.Q:
  match eq:
    case True{}:
      x
    case False{}:
      rec

def QEnv.get_at(env: QEnv(), +idx: U32, +i: U32) -> B.Q:
  match env:
    case Nil{}:
      B.Q.zero()
    case Con{x, rest}:
      QEnv.get_pick(x, QEnv.get_at(rest, U32.inc(idx), i), U32.is_eq(idx, i))

def QEnv.get(env: QEnv(), i: U32) -> B.Q:
  QEnv.get_at(env, 0, i)

def evalQ(+env: QEnv(), e: QExpr) -> B.Q:
  match e:
    case QC{c}:
      c
    case QV{v}:
      QEnv.get(env, v)
    case QAdd{a, b}:
      B.Q.add(evalQ(env, a), evalQ(env, b))
    case QSub{a, b}:
      B.Q.sub(evalQ(env, a), evalQ(env, b))
    case QNeg{a}:
      B.Q.neg(evalQ(env, a))
    case QMul{a, b}:
      B.Q.mul(evalQ(env, a), evalQ(env, b))

# ----------------------------------------------------------------------------
# 3. Sorted Monomials (`Mono()`) & Evaluation Soundness
# ----------------------------------------------------------------------------

def Mono() -> Data:
  List<&2, U32>

def Mono.cmp_step(c: Cmp, rec: Cmp) -> Cmp:
  match c:
    case LT{}:
      LT{}
    case EQ{}:
      rec
    case GT{}:
      GT{}

def Mono.cmp(m1: Mono(), m2: Mono()) -> Cmp:
  match m1 m2:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{_, _}:
      LT{}
    case Con{_, _} Nil{}:
      GT{}
    case Con{i, r1} Con{j, r2}:
      Mono.cmp_step(U32.cmp(i, j), Mono.cmp(r1, r2))

def Mono.cmp_step_eq(c: Cmp, rec: Cmp, h: {Mono.cmp_step(c, rec) == EQ{} : Cmp}) -> B.PAnd<&2, &2, {c == EQ{} : Cmp}, {rec == EQ{} : Cmp}>:
  match c h:
    case LT{} h:
      B.Empty.elim(B.PAnd<&2, &2, {LT{} == EQ{} : Cmp}, {rec == EQ{} : Cmp}>, Cmp.lt_ne_eq(h))
    case EQ{} h:
      B.AndIntro{{==}, h}
    case GT{} h:
      B.Empty.elim(B.PAnd<&2, &2, {GT{} == EQ{} : Cmp}, {rec == EQ{} : Cmp}>, Cmp.gt_ne_eq(h))

def Mono.con_cong(-i: U32, -j: U32, -r1: Mono(), -r2: Mono(), hi: {i == j : U32}, hr: {r1 == r2 : Mono()}) -> {Con{i, r1} == Con{j, r2} : Mono()}:
  %hi : {Con{i, r1} == Con{_, r2} : Mono()}
  %hr : {Con{i, r1} == Con{i, _} : Mono()}
  {==}

def Mono.cmp_eq.unpack(+i: U32, +r1: Mono(), +j: U32, +r2: Mono(), pr: B.PAnd<&2, &2, {U32.cmp(i, j) == EQ{} : Cmp}, {Mono.cmp(r1, r2) == EQ{} : Cmp}>, hr: {Mono.cmp(r1, r2) == EQ{} : Cmp} -> {r1 == r2 : Mono()}) -> {Con{i, r1} == Con{j, r2} : Mono()}:
  B.AndIntro{hij, hrr} = pr
  Mono.con_cong(i, j, r1, r2, U32.cmp_eq(i, j, hij), hr(hrr))

def Mono.cmp_eq(m1: Mono(), m2: Mono(), h: {Mono.cmp(m1, m2) == EQ{} : Cmp}) -> {m1 == m2 : Mono()}:
  match m1 m2 h:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{j, r2} h:
      B.Empty.elim({Nil{} == Con{j, r2} : Mono()}, Cmp.lt_ne_eq(h))
    case Con{i, r1} Nil{} h:
      B.Empty.elim({Con{i, r1} == Nil{} : Mono()}, Cmp.gt_ne_eq(h))
    case Con{+i, +r1} Con{+j, +r2} h:
      Mono.cmp_eq.unpack(i, r1, j, r2, Mono.cmp_step_eq(U32.cmp(i, j), Mono.cmp(r1, r2), h), hrr => Mono.cmp_eq(r1, r2, hrr))

def Mono.insert_pick(x: U32, y: U32, ys: Mono(), rec: Mono(), le: Bool) -> Mono():
  match le:
    case True{}:
      Con{x, Con{y, ys}}
    case False{}:
      Con{y, rec}

def Mono.insert(+x: U32, m: Mono()) -> Mono():
  match m:
    case Nil{}:
      Con{x, Nil{}}
    case Con{+y, +ys}:
      Mono.insert_pick(x, y, ys, Mono.insert(x, ys), U32.is_le(x, y))

def Mono.mul(m1: Mono(), +m2: Mono()) -> Mono():
  match m1:
    case Nil{}:
      m2
    case Con{x, r1}:
      Mono.insert(x, Mono.mul(r1, m2))

def evalMono(+env: QEnv(), m: Mono()) -> B.Q:
  match m:
    case Nil{}:
      B.Q.one()
    case Con{x, rest}:
      B.Q.mul(QEnv.get(env, x), evalMono(env, rest))

def Mono.eval_insert.pick(+env: QEnv(), +x: U32, +y: U32, +ys: Mono(), +rec: Mono(), ih: B.Q.eq(evalMono(env, rec), B.Q.mul(QEnv.get(env, x), evalMono(env, ys))), le: Bool) -> B.Q.eq(evalMono(env, Mono.insert_pick(x, y, ys, rec, le)), B.Q.mul(QEnv.get(env, x), B.Q.mul(QEnv.get(env, y), evalMono(env, ys)))):
  match le:
    case True{}:
      B.Q.eq_refl(B.Q.mul(QEnv.get(env, x), B.Q.mul(QEnv.get(env, y), evalMono(env, ys))))
    case False{}:
      +vx = QEnv.get(env, x)
      +vy = QEnv.get(env, y)
      +vys = evalMono(env, ys)
      s1 = B.Q.mul_congr_r(vy, evalMono(env, rec), B.Q.mul(vx, vys), ih)
      s2 = B.Q.eq_sym(B.Q.mul(B.Q.mul(vy, vx), vys), B.Q.mul(vy, B.Q.mul(vx, vys)), B.Q.mul_assoc(vy, vx, vys))
      s3 = B.Q.mul_congr(B.Q.mul(vy, vx), B.Q.mul(vx, vy), vys, vys, B.Q.mul_comm(vy, vx), B.Q.eq_refl(vys))
      s4 = B.Q.mul_assoc(vx, vy, vys)
      B.Q.eq_trans(B.Q.mul(vy, evalMono(env, rec)), B.Q.mul(vy, B.Q.mul(vx, vys)), B.Q.mul(vx, B.Q.mul(vy, vys)), s1,
        B.Q.eq_trans(B.Q.mul(vy, B.Q.mul(vx, vys)), B.Q.mul(B.Q.mul(vy, vx), vys), B.Q.mul(vx, B.Q.mul(vy, vys)), s2,
          B.Q.eq_trans(B.Q.mul(B.Q.mul(vy, vx), vys), B.Q.mul(B.Q.mul(vx, vy), vys), B.Q.mul(vx, B.Q.mul(vy, vys)), s3, s4)))

def Mono.eval_insert(+env: QEnv(), +x: U32, +m: Mono()) -> B.Q.eq(evalMono(env, Mono.insert(x, m)), B.Q.mul(QEnv.get(env, x), evalMono(env, m))):
  match m:
    case Nil{}:
      B.Q.eq_refl(B.Q.mul(QEnv.get(env, x), B.Q.one()))
    case Con{y, ys}:
      Mono.eval_insert.pick(env, x, y, ys, Mono.insert(x, ys), Mono.eval_insert(env, x, ys), U32.is_le(x, y))

def Mono.eval_mul(+env: QEnv(), +m1: Mono(), +m2: Mono()) -> B.Q.eq(evalMono(env, Mono.mul(m1, m2)), B.Q.mul(evalMono(env, m1), evalMono(env, m2))):
  match m1:
    case Nil{}:
      B.Q.eq_sym(B.Q.mul(B.Q.one(), evalMono(env, m2)), evalMono(env, m2), B.Q.mul_one_l(evalMono(env, m2)))
    case Con{x, r1}:
      +vx = QEnv.get(env, x)
      +vr1 = evalMono(env, r1)
      +vm2 = evalMono(env, m2)
      s1 = Mono.eval_insert(env, x, Mono.mul(r1, m2))
      s2 = B.Q.mul_congr_r(vx, evalMono(env, Mono.mul(r1, m2)), B.Q.mul(vr1, vm2), Mono.eval_mul(env, r1, m2))
      s3 = B.Q.eq_sym(B.Q.mul(B.Q.mul(vx, vr1), vm2), B.Q.mul(vx, B.Q.mul(vr1, vm2)), B.Q.mul_assoc(vx, vr1, vm2))
      B.Q.eq_trans(evalMono(env, Mono.insert(x, Mono.mul(r1, m2))), B.Q.mul(vx, evalMono(env, Mono.mul(r1, m2))), B.Q.mul(B.Q.mul(vx, vr1), vm2), s1,
        B.Q.eq_trans(B.Q.mul(vx, evalMono(env, Mono.mul(r1, m2))), B.Q.mul(vx, B.Q.mul(vr1, vm2)), B.Q.mul(B.Q.mul(vx, vr1), vm2), s2, s3))

# ----------------------------------------------------------------------------
# 4. Canonical Sparse Polynomials (`QTerm`, `QPoly()`) & Soundness
# ----------------------------------------------------------------------------

type QTerm is Data:
  QTerm{c: B.Q, m: Mono()}

def QPoly() -> Data:
  List<&2, QTerm>

def evalPoly(+env: QEnv(), p: QPoly()) -> B.Q:
  match p:
    case Nil{}:
      B.Q.zero()
    case Con{QTerm{c, m}, rest}:
      B.Q.add(B.Q.mul(c, evalMono(env, m)), evalPoly(env, rest))

def QPoly.is_zero(p: QPoly()) -> Bool:
  match p:
    case Nil{}:
      True{}
    case Con{QTerm{c, _}, rest}:
      Bool.and(B.Q.is_zero(c), QPoly.is_zero(rest))

def QPoly.eval_is_zero(+env: QEnv(), +p: QPoly(), +h: {QPoly.is_zero(p) == True{} : Bool}) -> B.Q.eq(evalPoly(env, p), B.Q.zero()):
  match p h:
    case Nil{} _:
      B.Q.eq_refl(B.Q.zero())
    case Con{QTerm{c, m}, rest} h:
      hc = B.Q.eq_zero_of_is_zero(c, B.Bool.and_left(B.Q.is_zero(c), QPoly.is_zero(rest), h))
      hr = QPoly.eval_is_zero(env, rest, B.Bool.and_right(B.Q.is_zero(c), QPoly.is_zero(rest), h))
      +vm = evalMono(env, m)
      s1 = B.Q.eq_trans(B.Q.mul(c, vm), B.Q.mul(B.Q.zero(), vm), B.Q.zero(),
        B.Q.mul_congr(c, B.Q.zero(), vm, vm, hc, B.Q.eq_refl(vm)), B.Q.mul_zero_l(vm))
      B.Q.eq_trans(B.Q.add(B.Q.mul(c, vm), evalPoly(env, rest)), B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(c, vm), B.Q.zero(), evalPoly(env, rest), B.Q.zero(), s1, hr),
        B.Q.add_zero_r(B.Q.zero()))

def QPoly.insert_nz_eq(c3: B.Q, m: Mono(), rest: QPoly(), z: Bool) -> QPoly():
  match z:
    case True{}:
      rest
    case False{}:
      Con{QTerm{c3, m}, rest}

def QPoly.insert_nz_cmp(c: B.Q, m: Mono(), c2: B.Q, m2: Mono(), rest: QPoly(), rec: QPoly(), cmp: Cmp) -> QPoly():
  match cmp:
    case LT{}:
      Con{QTerm{c, m}, Con{QTerm{c2, m2}, rest}}
    case EQ{}:
      +c3 = B.Q.norm(B.Q.add(c, c2))
      QPoly.insert_nz_eq(c3, m, rest, B.Q.is_zero(c3))
    case GT{}:
      Con{QTerm{c2, m2}, rec}

def QPoly.insert_nz(+c: B.Q, +m: Mono(), p: QPoly()) -> QPoly():
  match p:
    case Nil{}:
      Con{QTerm{c, m}, Nil{}}
    case Con{QTerm{+c2, +m2}, +rest}:
      QPoly.insert_nz_cmp(c, m, c2, m2, rest, QPoly.insert_nz(c, m, rest), Mono.cmp(m, m2))

def QPoly.insert_pick(c: B.Q, m: Mono(), p: QPoly(), z: Bool) -> QPoly():
  match z:
    case True{}:
      p
    case False{}:
      QPoly.insert_nz(B.Q.norm(c), m, p)

def QPoly.insert(+c: B.Q, +m: Mono(), +p: QPoly()) -> QPoly():
  QPoly.insert_pick(c, m, p, B.Q.is_zero(c))

def QPoly.add(p1: QPoly(), +p2: QPoly()) -> QPoly():
  match p1:
    case Nil{}:
      p2
    case Con{QTerm{c, m}, r1}:
      QPoly.insert(c, m, QPoly.add(r1, p2))

def QPoly.neg(p: QPoly()) -> QPoly():
  match p:
    case Nil{}:
      Nil{}
    case Con{QTerm{c, m}, rest}:
      Con{QTerm{B.Q.neg(c), m}, QPoly.neg(rest)}

def QPoly.mul_term(+c: B.Q, +m: Mono(), p: QPoly()) -> QPoly():
  match p:
    case Nil{}:
      Nil{}
    case Con{QTerm{c2, m2}, rest}:
      QPoly.insert(B.Q.mul(c, c2), Mono.mul(m, m2), QPoly.mul_term(c, m, rest))

def QPoly.mul(p1: QPoly(), +p2: QPoly()) -> QPoly():
  match p1:
    case Nil{}:
      Nil{}
    case Con{QTerm{c, m}, r1}:
      QPoly.add(QPoly.mul_term(c, m, p2), QPoly.mul(r1, p2))

def QPoly.norm(e: QExpr) -> QPoly():
  match e:
    case QC{c}:
      QPoly.insert(c, Nil{}, Nil{})
    case QV{v}:
      Con{QTerm{B.Q.one(), Con{v, Nil{}}}, Nil{}}
    case QAdd{a, b}:
      QPoly.add(QPoly.norm(a), QPoly.norm(b))
    case QSub{a, b}:
      QPoly.add(QPoly.norm(a), QPoly.neg(QPoly.norm(b)))
    case QNeg{a}:
      QPoly.neg(QPoly.norm(a))
    case QMul{a, b}:
      QPoly.mul(QPoly.norm(a), QPoly.norm(b))

# --- Proofs for `QPoly()` operations ---

def QPoly.eval_insert_nz_eq(+env: QEnv(), +c3: B.Q, +m: Mono(), +rest: QPoly(), z: Bool, hz: {B.Q.is_zero(c3) == z : Bool}) -> B.Q.eq(evalPoly(env, QPoly.insert_nz_eq(c3, m, rest, z)), B.Q.add(B.Q.mul(c3, evalMono(env, m)), evalPoly(env, rest))):
  match z hz:
    case True{} hz:
      +vm = evalMono(env, m)
      +vr = evalPoly(env, rest)
      hc = B.Q.eq_zero_of_is_zero(c3, hz)
      s1 = B.Q.eq_trans(B.Q.mul(c3, vm), B.Q.mul(B.Q.zero(), vm), B.Q.zero(),
        B.Q.mul_congr(c3, B.Q.zero(), vm, vm, hc, B.Q.eq_refl(vm)), B.Q.mul_zero_l(vm))
      s2 = B.Q.eq_trans(B.Q.add(B.Q.mul(c3, vm), vr), B.Q.add(B.Q.zero(), vr), vr,
        B.Q.add_congr(B.Q.mul(c3, vm), B.Q.zero(), vr, vr, s1, B.Q.eq_refl(vr)), B.Q.add_zero_l(vr))
      B.Q.eq_sym(B.Q.add(B.Q.mul(c3, vm), vr), vr, s2)
    case False{} _:
      B.Q.eq_refl(B.Q.add(B.Q.mul(c3, evalMono(env, m)), evalPoly(env, rest)))

def QPoly.eval_insert_nz_eq_comb(+env: QEnv(), +c: B.Q, +m: Mono(), +c2: B.Q, +m2: Mono(), +rest: QPoly(), em: {m == m2 : Mono()}) -> B.Q.eq(B.Q.add(B.Q.mul(B.Q.norm(B.Q.add(c, c2)), evalMono(env, m)), evalPoly(env, rest)), B.Q.add(B.Q.mul(c, evalMono(env, m)), B.Q.add(B.Q.mul(c2, evalMono(env, m2)), evalPoly(env, rest)))):
  %em : B.Q.eq(B.Q.add(B.Q.mul(B.Q.norm(B.Q.add(c, c2)), evalMono(env, m)), evalPoly(env, rest)), B.Q.add(B.Q.mul(c, evalMono(env, m)), B.Q.add(B.Q.mul(c2, evalMono(env, _)), evalPoly(env, rest))))
  +vm = evalMono(env, m)
  +vr = evalPoly(env, rest)
  s1 = B.Q.add_congr(B.Q.mul(B.Q.norm(B.Q.add(c, c2)), vm), B.Q.mul(B.Q.add(c, c2), vm), vr, vr,
    B.Q.mul_congr(B.Q.norm(B.Q.add(c, c2)), B.Q.add(c, c2), vm, vm, B.Q.norm_eq(B.Q.add(c, c2)), B.Q.eq_refl(vm)), B.Q.eq_refl(vr))
  s2 = B.Q.add_congr(B.Q.mul(B.Q.add(c, c2), vm), B.Q.add(B.Q.mul(c, vm), B.Q.mul(c2, vm)), vr, vr,
    B.Q.add_mul_r(c, c2, vm), B.Q.eq_refl(vr))
  s3 = B.Q.add_assoc(B.Q.mul(c, vm), B.Q.mul(c2, vm), vr)
  B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.norm(B.Q.add(c, c2)), vm), vr), B.Q.add(B.Q.mul(B.Q.add(c, c2), vm), vr), B.Q.add(B.Q.mul(c, vm), B.Q.add(B.Q.mul(c2, vm), vr)), s1,
    B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.add(c, c2), vm), vr), B.Q.add(B.Q.add(B.Q.mul(c, vm), B.Q.mul(c2, vm)), vr), B.Q.add(B.Q.mul(c, vm), B.Q.add(B.Q.mul(c2, vm), vr)), s2, s3))

def QPoly.eval_insert_nz_cmp(+env: QEnv(), +c: B.Q, +m: Mono(), +c2: B.Q, +m2: Mono(), +rest: QPoly(), +rec: QPoly(), ih: B.Q.eq(evalPoly(env, rec), B.Q.add(B.Q.mul(c, evalMono(env, m)), evalPoly(env, rest))), cmp: Cmp, hcmp: {Mono.cmp(m, m2) == cmp : Cmp}) -> B.Q.eq(evalPoly(env, QPoly.insert_nz_cmp(c, m, c2, m2, rest, rec, cmp)), B.Q.add(B.Q.mul(c, evalMono(env, m)), B.Q.add(B.Q.mul(c2, evalMono(env, m2)), evalPoly(env, rest)))):
  match cmp hcmp:
    case LT{} _:
      B.Q.eq_refl(B.Q.add(B.Q.mul(c, evalMono(env, m)), B.Q.add(B.Q.mul(c2, evalMono(env, m2)), evalPoly(env, rest))))
    case EQ{} hcmp:
      +c3 = B.Q.norm(B.Q.add(c, c2))
      +t1 = B.Q.mul(c, evalMono(env, m))
      +t2 = B.Q.mul(c2, evalMono(env, m2))
      +vr = evalPoly(env, rest)
      em = Mono.cmp_eq(m, m2, hcmp)
      s1 = QPoly.eval_insert_nz_eq(env, c3, m, rest, B.Q.is_zero(c3), {==})
      s2 = QPoly.eval_insert_nz_eq_comb(env, c, m, c2, m2, rest, em)
      B.Q.eq_trans(evalPoly(env, QPoly.insert_nz_eq(c3, m, rest, B.Q.is_zero(c3))), B.Q.add(B.Q.mul(c3, evalMono(env, m)), vr), B.Q.add(t1, B.Q.add(t2, vr)), s1, s2)
    case GT{} _:
      +t1 = B.Q.mul(c, evalMono(env, m))
      +t2 = B.Q.mul(c2, evalMono(env, m2))
      +vr = evalPoly(env, rest)
      s1 = B.Q.add_congr(t2, t2, evalPoly(env, rec), B.Q.add(t1, vr), B.Q.eq_refl(t2), ih)
      s2 = B.Q.eq_sym(B.Q.add(B.Q.add(t2, t1), vr), B.Q.add(t2, B.Q.add(t1, vr)), B.Q.add_assoc(t2, t1, vr))
      s3 = B.Q.add_congr(B.Q.add(t2, t1), B.Q.add(t1, t2), vr, vr, B.Q.add_comm(t2, t1), B.Q.eq_refl(vr))
      s4 = B.Q.add_assoc(t1, t2, vr)
      B.Q.eq_trans(B.Q.add(t2, evalPoly(env, rec)), B.Q.add(t2, B.Q.add(t1, vr)), B.Q.add(t1, B.Q.add(t2, vr)), s1,
        B.Q.eq_trans(B.Q.add(t2, B.Q.add(t1, vr)), B.Q.add(B.Q.add(t2, t1), vr), B.Q.add(t1, B.Q.add(t2, vr)), s2,
          B.Q.eq_trans(B.Q.add(B.Q.add(t2, t1), vr), B.Q.add(B.Q.add(t1, t2), vr), B.Q.add(t1, B.Q.add(t2, vr)), s3, s4)))

def QPoly.eval_insert_nz(+env: QEnv(), +c: B.Q, +m: Mono(), +p: QPoly()) -> B.Q.eq(evalPoly(env, QPoly.insert_nz(c, m, p)), B.Q.add(B.Q.mul(c, evalMono(env, m)), evalPoly(env, p))):
  match p:
    case Nil{}:
      B.Q.eq_refl(B.Q.add(B.Q.mul(c, evalMono(env, m)), B.Q.zero()))
    case Con{QTerm{c2, m2}, rest}:
      QPoly.eval_insert_nz_cmp(env, c, m, c2, m2, rest, QPoly.insert_nz(c, m, rest), QPoly.eval_insert_nz(env, c, m, rest), Mono.cmp(m, m2), {==})

def QPoly.eval_insert_pick(+env: QEnv(), +c: B.Q, +m: Mono(), +p: QPoly(), z: Bool, hz: {B.Q.is_zero(c) == z : Bool}) -> B.Q.eq(evalPoly(env, QPoly.insert_pick(c, m, p, z)), B.Q.add(B.Q.mul(c, evalMono(env, m)), evalPoly(env, p))):
  match z hz:
    case True{} hz:
      +vm = evalMono(env, m)
      +vp = evalPoly(env, p)
      hc = B.Q.eq_zero_of_is_zero(c, hz)
      s1 = B.Q.eq_trans(B.Q.mul(c, vm), B.Q.mul(B.Q.zero(), vm), B.Q.zero(),
        B.Q.mul_congr(c, B.Q.zero(), vm, vm, hc, B.Q.eq_refl(vm)), B.Q.mul_zero_l(vm))
      s2 = B.Q.eq_trans(B.Q.add(B.Q.mul(c, vm), vp), B.Q.add(B.Q.zero(), vp), vp,
        B.Q.add_congr(B.Q.mul(c, vm), B.Q.zero(), vp, vp, s1, B.Q.eq_refl(vp)), B.Q.add_zero_l(vp))
      B.Q.eq_sym(B.Q.add(B.Q.mul(c, vm), vp), vp, s2)
    case False{} _:
      +vm = evalMono(env, m)
      +vp = evalPoly(env, p)
      s1 = QPoly.eval_insert_nz(env, B.Q.norm(c), m, p)
      s2 = B.Q.add_congr(B.Q.mul(B.Q.norm(c), vm), B.Q.mul(c, vm), vp, vp,
        B.Q.mul_congr(B.Q.norm(c), c, vm, vm, B.Q.norm_eq(c), B.Q.eq_refl(vm)), B.Q.eq_refl(vp))
      B.Q.eq_trans(evalPoly(env, QPoly.insert_nz(B.Q.norm(c), m, p)), B.Q.add(B.Q.mul(B.Q.norm(c), vm), vp), B.Q.add(B.Q.mul(c, vm), vp), s1, s2)

def QPoly.eval_insert(+env: QEnv(), +c: B.Q, +m: Mono(), +p: QPoly()) -> B.Q.eq(evalPoly(env, QPoly.insert(c, m, p)), B.Q.add(B.Q.mul(c, evalMono(env, m)), evalPoly(env, p))):
  QPoly.eval_insert_pick(env, c, m, p, B.Q.is_zero(c), {==})

def QPoly.eval_add(+env: QEnv(), +p1: QPoly(), +p2: QPoly()) -> B.Q.eq(evalPoly(env, QPoly.add(p1, p2)), B.Q.add(evalPoly(env, p1), evalPoly(env, p2))):
  match p1:
    case Nil{}:
      B.Q.eq_sym(B.Q.add(B.Q.zero(), evalPoly(env, p2)), evalPoly(env, p2), B.Q.add_zero_l(evalPoly(env, p2)))
    case Con{QTerm{c, m}, r1}:
      +t = B.Q.mul(c, evalMono(env, m))
      +vr1 = evalPoly(env, r1)
      +vp2 = evalPoly(env, p2)
      s1 = QPoly.eval_insert(env, c, m, QPoly.add(r1, p2))
      s2 = B.Q.add_congr(t, t, evalPoly(env, QPoly.add(r1, p2)), B.Q.add(vr1, vp2), B.Q.eq_refl(t), QPoly.eval_add(env, r1, p2))
      s3 = B.Q.eq_sym(B.Q.add(B.Q.add(t, vr1), vp2), B.Q.add(t, B.Q.add(vr1, vp2)), B.Q.add_assoc(t, vr1, vp2))
      B.Q.eq_trans(evalPoly(env, QPoly.insert(c, m, QPoly.add(r1, p2))), B.Q.add(t, evalPoly(env, QPoly.add(r1, p2))), B.Q.add(B.Q.add(t, vr1), vp2), s1,
        B.Q.eq_trans(B.Q.add(t, evalPoly(env, QPoly.add(r1, p2))), B.Q.add(t, B.Q.add(vr1, vp2)), B.Q.add(B.Q.add(t, vr1), vp2), s2, s3))

def QPoly.eval_neg(+env: QEnv(), +p: QPoly()) -> B.Q.eq(evalPoly(env, QPoly.neg(p)), B.Q.neg(evalPoly(env, p))):
  match p:
    case Nil{}:
      B.Q.eq_refl(B.Q.zero())
    case Con{QTerm{c, m}, rest}:
      +vm = evalMono(env, m)
      +vr = evalPoly(env, rest)
      s1 = B.Q.add_congr(B.Q.mul(B.Q.neg(c), vm), B.Q.neg(B.Q.mul(c, vm)), evalPoly(env, QPoly.neg(rest)), B.Q.neg(vr),
        B.Q.mul_neg_l(c, vm), QPoly.eval_neg(env, rest))
      s2 = B.Q.eq_sym(B.Q.neg(B.Q.add(B.Q.mul(c, vm), vr)), B.Q.add(B.Q.neg(B.Q.mul(c, vm)), B.Q.neg(vr)), B.Q.neg_add(B.Q.mul(c, vm), vr))
      B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.neg(c), vm), evalPoly(env, QPoly.neg(rest))), B.Q.add(B.Q.neg(B.Q.mul(c, vm)), B.Q.neg(vr)), B.Q.neg(B.Q.add(B.Q.mul(c, vm), vr)), s1, s2)

def QPoly.eval_mul_term(+env: QEnv(), +c: B.Q, +m: Mono(), +p: QPoly()) -> B.Q.eq(evalPoly(env, QPoly.mul_term(c, m, p)), B.Q.mul(B.Q.mul(c, evalMono(env, m)), evalPoly(env, p))):
  match p:
    case Nil{}:
      B.Q.eq_sym(B.Q.mul(B.Q.mul(c, evalMono(env, m)), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(B.Q.mul(c, evalMono(env, m))))
    case Con{QTerm{c2, m2}, rest}:
      +vm = evalMono(env, m)
      +t1 = B.Q.mul(c, vm)
      +vm2 = evalMono(env, m2)
      +t2 = B.Q.mul(c2, vm2)
      +vr = evalPoly(env, rest)
      s1 = QPoly.eval_insert(env, B.Q.mul(c, c2), Mono.mul(m, m2), QPoly.mul_term(c, m, rest))
      mEq = B.Q.mul_congr_r(B.Q.mul(c, c2), evalMono(env, Mono.mul(m, m2)), B.Q.mul(vm, vm2), Mono.eval_mul(env, m, m2))
      reord = B.Q.eq_trans(B.Q.mul(B.Q.mul(c, c2), B.Q.mul(vm, vm2)), B.Q.mul(c, B.Q.mul(c2, B.Q.mul(vm, vm2))), B.Q.mul(t1, t2),
        B.Q.mul_assoc(c, c2, B.Q.mul(vm, vm2)),
        B.Q.eq_trans(B.Q.mul(c, B.Q.mul(c2, B.Q.mul(vm, vm2))), B.Q.mul(c, B.Q.mul(vm, t2)), B.Q.mul(t1, t2),
          B.Q.mul_congr_r(c, B.Q.mul(c2, B.Q.mul(vm, vm2)), B.Q.mul(vm, t2),
            B.Q.eq_trans(B.Q.mul(c2, B.Q.mul(vm, vm2)), B.Q.mul(B.Q.mul(c2, vm), vm2), B.Q.mul(vm, t2),
              B.Q.eq_sym(B.Q.mul(B.Q.mul(c2, vm), vm2), B.Q.mul(c2, B.Q.mul(vm, vm2)), B.Q.mul_assoc(c2, vm, vm2)),
              B.Q.eq_trans(B.Q.mul(B.Q.mul(c2, vm), vm2), B.Q.mul(B.Q.mul(vm, c2), vm2), B.Q.mul(vm, t2),
                B.Q.mul_congr(B.Q.mul(c2, vm), B.Q.mul(vm, c2), vm2, vm2, B.Q.mul_comm(c2, vm), B.Q.eq_refl(vm2)),
                B.Q.mul_assoc(vm, c2, vm2)))),
          B.Q.eq_sym(B.Q.mul(t1, t2), B.Q.mul(c, B.Q.mul(vm, t2)), B.Q.mul_assoc(c, vm, t2))))
      termEq = B.Q.eq_trans(B.Q.mul(B.Q.mul(c, c2), evalMono(env, Mono.mul(m, m2))), B.Q.mul(B.Q.mul(c, c2), B.Q.mul(vm, vm2)), B.Q.mul(t1, t2), mEq, reord)
      s2 = B.Q.add_congr(B.Q.mul(B.Q.mul(c, c2), evalMono(env, Mono.mul(m, m2))), B.Q.mul(t1, t2), evalPoly(env, QPoly.mul_term(c, m, rest)), B.Q.mul(t1, vr), termEq, QPoly.eval_mul_term(env, c, m, rest))
      s3 = B.Q.eq_sym(B.Q.mul(t1, B.Q.add(t2, vr)), B.Q.add(B.Q.mul(t1, t2), B.Q.mul(t1, vr)), B.Q.mul_add(t1, t2, vr))
      B.Q.eq_trans(evalPoly(env, QPoly.insert(B.Q.mul(c, c2), Mono.mul(m, m2), QPoly.mul_term(c, m, rest))),
        B.Q.add(B.Q.mul(B.Q.mul(c, c2), evalMono(env, Mono.mul(m, m2))), evalPoly(env, QPoly.mul_term(c, m, rest))),
        B.Q.mul(t1, B.Q.add(t2, vr)),
        s1,
        B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.mul(c, c2), evalMono(env, Mono.mul(m, m2))), evalPoly(env, QPoly.mul_term(c, m, rest))),
          B.Q.add(B.Q.mul(t1, t2), B.Q.mul(t1, vr)), B.Q.mul(t1, B.Q.add(t2, vr)), s2, s3))

def QPoly.eval_mul(+env: QEnv(), +p1: QPoly(), +p2: QPoly()) -> B.Q.eq(evalPoly(env, QPoly.mul(p1, p2)), B.Q.mul(evalPoly(env, p1), evalPoly(env, p2))):
  match p1:
    case Nil{}:
      B.Q.eq_sym(B.Q.mul(B.Q.zero(), evalPoly(env, p2)), B.Q.zero(), B.Q.mul_zero_l(evalPoly(env, p2)))
    case Con{QTerm{c, m}, r1}:
      +vp2 = evalPoly(env, p2)
      +t = B.Q.mul(c, evalMono(env, m))
      +vr1 = evalPoly(env, r1)
      s1 = QPoly.eval_add(env, QPoly.mul_term(c, m, p2), QPoly.mul(r1, p2))
      s2 = B.Q.add_congr(evalPoly(env, QPoly.mul_term(c, m, p2)), B.Q.mul(t, vp2), evalPoly(env, QPoly.mul(r1, p2)), B.Q.mul(vr1, vp2),
        QPoly.eval_mul_term(env, c, m, p2), QPoly.eval_mul(env, r1, p2))
      s3 = B.Q.eq_sym(B.Q.mul(B.Q.add(t, vr1), vp2), B.Q.add(B.Q.mul(t, vp2), B.Q.mul(vr1, vp2)), B.Q.add_mul_r(t, vr1, vp2))
      B.Q.eq_trans(evalPoly(env, QPoly.add(QPoly.mul_term(c, m, p2), QPoly.mul(r1, p2))),
        B.Q.add(evalPoly(env, QPoly.mul_term(c, m, p2)), evalPoly(env, QPoly.mul(r1, p2))),
        B.Q.mul(B.Q.add(t, vr1), vp2),
        s1,
        B.Q.eq_trans(B.Q.add(evalPoly(env, QPoly.mul_term(c, m, p2)), evalPoly(env, QPoly.mul(r1, p2))),
          B.Q.add(B.Q.mul(t, vp2), B.Q.mul(vr1, vp2)), B.Q.mul(B.Q.add(t, vr1), vp2), s2, s3))

# ----------------------------------------------------------------------------
# 5. Core Reflective Soundness Theorems (`Ring.eval_norm`, `Ring.q_eq`)
# ----------------------------------------------------------------------------

def Ring.eval_norm(+env: QEnv(), +e: QExpr) -> B.Q.eq(evalPoly(env, QPoly.norm(e)), evalQ(env, e)):
  match e:
    case QC{c}:
      s1 = QPoly.eval_insert(env, c, Nil{}, Nil{})
      s2 = B.Q.eq_trans(B.Q.add(B.Q.mul(c, B.Q.one()), B.Q.zero()), B.Q.mul(c, B.Q.one()), c, B.Q.add_zero_r(B.Q.mul(c, B.Q.one())), B.Q.mul_one_r(c))
      B.Q.eq_trans(evalPoly(env, QPoly.insert(c, Nil{}, Nil{})), B.Q.add(B.Q.mul(c, B.Q.one()), B.Q.zero()), c, s1, s2)
    case QV{v}:
      +x = QEnv.get(env, v)
      s1 = B.Q.add_zero_r(B.Q.mul(B.Q.one(), B.Q.mul(x, B.Q.one())))
      s2 = B.Q.mul_one_l(B.Q.mul(x, B.Q.one()))
      s3 = B.Q.mul_one_r(x)
      B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.one(), B.Q.mul(x, B.Q.one())), B.Q.zero()), B.Q.mul(B.Q.one(), B.Q.mul(x, B.Q.one())), x, s1,
        B.Q.eq_trans(B.Q.mul(B.Q.one(), B.Q.mul(x, B.Q.one())), B.Q.mul(x, B.Q.one()), x, s2, s3))
    case QAdd{a, b}:
      B.Q.eq_trans(evalPoly(env, QPoly.add(QPoly.norm(a), QPoly.norm(b))),
        B.Q.add(evalPoly(env, QPoly.norm(a)), evalPoly(env, QPoly.norm(b))),
        B.Q.add(evalQ(env, a), evalQ(env, b)),
        QPoly.eval_add(env, QPoly.norm(a), QPoly.norm(b)),
        B.Q.add_congr(evalPoly(env, QPoly.norm(a)), evalQ(env, a), evalPoly(env, QPoly.norm(b)), evalQ(env, b), Ring.eval_norm(env, a), Ring.eval_norm(env, b)))
    case QSub{a, b}:
      s1 = QPoly.eval_add(env, QPoly.norm(a), QPoly.neg(QPoly.norm(b)))
      s2 = B.Q.add_congr(evalPoly(env, QPoly.norm(a)), evalQ(env, a), evalPoly(env, QPoly.neg(QPoly.norm(b))), B.Q.neg(evalQ(env, b)),
        Ring.eval_norm(env, a),
        B.Q.eq_trans(evalPoly(env, QPoly.neg(QPoly.norm(b))), B.Q.neg(evalPoly(env, QPoly.norm(b))), B.Q.neg(evalQ(env, b)),
          QPoly.eval_neg(env, QPoly.norm(b)), B.Q.neg_congr(evalPoly(env, QPoly.norm(b)), evalQ(env, b), Ring.eval_norm(env, b))))
      B.Q.eq_trans(evalPoly(env, QPoly.add(QPoly.norm(a), QPoly.neg(QPoly.norm(b)))),
        B.Q.add(evalPoly(env, QPoly.norm(a)), evalPoly(env, QPoly.neg(QPoly.norm(b)))),
        B.Q.sub(evalQ(env, a), evalQ(env, b)), s1, s2)
    case QNeg{a}:
      B.Q.eq_trans(evalPoly(env, QPoly.neg(QPoly.norm(a))), B.Q.neg(evalPoly(env, QPoly.norm(a))), B.Q.neg(evalQ(env, a)),
        QPoly.eval_neg(env, QPoly.norm(a)), B.Q.neg_congr(evalPoly(env, QPoly.norm(a)), evalQ(env, a), Ring.eval_norm(env, a)))
    case QMul{a, b}:
      B.Q.eq_trans(evalPoly(env, QPoly.mul(QPoly.norm(a), QPoly.norm(b))),
        B.Q.mul(evalPoly(env, QPoly.norm(a)), evalPoly(env, QPoly.norm(b))),
        B.Q.mul(evalQ(env, a), evalQ(env, b)),
        QPoly.eval_mul(env, QPoly.norm(a), QPoly.norm(b)),
        B.Q.mul_congr(evalPoly(env, QPoly.norm(a)), evalQ(env, a), evalPoly(env, QPoly.norm(b)), evalQ(env, b), Ring.eval_norm(env, a), Ring.eval_norm(env, b)))

def Ring.q_zero(+env: QEnv(), +e: QExpr, h: {QPoly.is_zero(QPoly.norm(e)) == True{} : Bool}) -> B.Q.eq(evalQ(env, e), B.Q.zero()):
  B.Q.eq_trans(evalQ(env, e), evalPoly(env, QPoly.norm(e)), B.Q.zero(),
    B.Q.eq_sym(evalPoly(env, QPoly.norm(e)), evalQ(env, e), Ring.eval_norm(env, e)),
    QPoly.eval_is_zero(env, QPoly.norm(e), h))

def Ring.q_eq(+env: QEnv(), +e1: QExpr, +e2: QExpr, h: {QPoly.is_zero(QPoly.norm(QSub{e1, e2})) == True{} : Bool}) -> B.Q.eq(evalQ(env, e1), evalQ(env, e2)):
  B.Q.eq_of_sub_zero(evalQ(env, e1), evalQ(env, e2), Ring.q_zero(env, QSub{e1, e2}, h))

# ----------------------------------------------------------------------------
# 6. Ideal Membership (`EqHyp`, `Ring.q_eq_ideal`)
# ----------------------------------------------------------------------------

type EqHyp<-env: QEnv()> is Data:
  EqHyp{cof: QExpr, lhs: QExpr, rhs: QExpr, pf: B.Q.eq(evalQ(env, lhs), evalQ(env, rhs))}

def EqHyp.expr(-env: QEnv(), hs: List<&2, EqHyp<env>>) -> QExpr:
  match hs:
    case Nil{}:
      QC{B.Q.zero()}
    case Con{EqHyp{cof, lhs, rhs, _}, rest}:
      QAdd{QMul{cof, QSub{lhs, rhs}}, EqHyp.expr(env, rest)}

def EqHyp.eval_zero(+env: QEnv(), +hs: List<&2, EqHyp<env>>) -> B.Q.eq(evalQ(env, EqHyp.expr(env, hs)), B.Q.zero()):
  match hs:
    case Nil{}:
      B.Q.eq_refl(B.Q.zero())
    case Con{EqHyp{cof, lhs, rhs, pf}, rest}:
      +vc = evalQ(env, cof)
      +vl = evalQ(env, lhs)
      +vr = evalQ(env, rhs)
      sDiff = B.Q.sub_eq_zero_of_eq(vl, vr, pf)
      sTerm = B.Q.eq_trans(B.Q.mul(vc, B.Q.sub(vl, vr)), B.Q.mul(vc, B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(vc, B.Q.sub(vl, vr), B.Q.zero(), sDiff), B.Q.mul_zero_r(vc))
      sRest = EqHyp.eval_zero(env, rest)
      B.Q.eq_trans(B.Q.add(B.Q.mul(vc, B.Q.sub(vl, vr)), evalQ(env, EqHyp.expr(env, rest))),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(vc, B.Q.sub(vl, vr)), B.Q.zero(), evalQ(env, EqHyp.expr(env, rest)), B.Q.zero(), sTerm, sRest),
        B.Q.add_zero_r(B.Q.zero()))

def Ring.q_eq_ideal(
  +env: QEnv(),
  +e1: QExpr,
  +e2: QExpr,
  +hs: List<&2, EqHyp<env>>,
  h: {QPoly.is_zero(QPoly.norm(QSub{QSub{e1, e2}, EqHyp.expr(env, hs)})) == True{} : Bool}
) -> B.Q.eq(evalQ(env, e1), evalQ(env, e2)):
  hDiff = Ring.q_eq(env, QSub{e1, e2}, EqHyp.expr(env, hs), h)
  hZ = B.Q.eq_trans(B.Q.sub(evalQ(env, e1), evalQ(env, e2)), evalQ(env, EqHyp.expr(env, hs)), B.Q.zero(), hDiff, EqHyp.eval_zero(env, hs))
  B.Q.eq_of_sub_zero(evalQ(env, e1), evalQ(env, e2), hZ)

# ----------------------------------------------------------------------------
# 7. Farkas / Positivstellensatz Inequalities (`LeHyp`, `LtHyp`, `Ring.q_le_farkas`,
#    `Ring.q_lt_farkas`, `Ring.q_refute`)
# ----------------------------------------------------------------------------

type LeHyp<-env: QEnv()> is Data:
  LeHyp{w: QExpr, hw: B.Q.nonneg(evalQ(env, w)), lhs: QExpr, rhs: QExpr, pf: B.Q.le(evalQ(env, lhs), evalQ(env, rhs))}

def LeHyp.const(-env: QEnv(), w: B.Q, hw: B.Q.nonneg(w), lhs: QExpr, rhs: QExpr, pf: B.Q.le(evalQ(env, lhs), evalQ(env, rhs))) -> LeHyp<env>:
  LeHyp{QC{w}, hw, lhs, rhs, pf}

def LeHyp.expr(-env: QEnv(), ls: List<&2, LeHyp<env>>) -> QExpr:
  match ls:
    case Nil{}:
      QC{B.Q.zero()}
    case Con{LeHyp{w, _, lhs, rhs, _}, rest}:
      QAdd{QMul{w, QSub{rhs, lhs}}, LeHyp.expr(env, rest)}

def LeHyp.eval_nonneg(+env: QEnv(), +ls: List<&2, LeHyp<env>>) -> B.Q.nonneg(evalQ(env, LeHyp.expr(env, ls))):
  match ls:
    case Nil{}:
      B.Q.nonneg_zero()
    case Con{LeHyp{w, hw, lhs, rhs, pf}, rest}:
      hDiff = B.Q.nonneg_sub_of_le(evalQ(env, lhs), evalQ(env, rhs), pf)
      hTerm = B.Q.mul_nonneg(evalQ(env, w), B.Q.sub(evalQ(env, rhs), evalQ(env, lhs)), hw, hDiff)
      B.Q.add_nonneg(B.Q.mul(evalQ(env, w), B.Q.sub(evalQ(env, rhs), evalQ(env, lhs))), evalQ(env, LeHyp.expr(env, rest)), hTerm, LeHyp.eval_nonneg(env, rest))

def Sq.expr(sqs: List<&2, QExpr>) -> QExpr:
  match sqs:
    case Nil{}:
      QC{B.Q.zero()}
    case Con{+s, rest}:
      QAdd{QMul{s, s}, Sq.expr(rest)}

def Sq.eval_nonneg(+env: QEnv(), +sqs: List<&2, QExpr>) -> B.Q.nonneg(evalQ(env, Sq.expr(sqs))):
  match sqs:
    case Nil{}:
      B.Q.nonneg_zero()
    case Con{s, rest}:
      B.Q.add_nonneg(B.Q.sq(evalQ(env, s)), evalQ(env, Sq.expr(rest)), B.Q.sq_nonneg(evalQ(env, s)), Sq.eval_nonneg(env, rest))

def Farkas.cert(-env: QEnv(), k0: B.Q, ls: List<&2, LeHyp<env>>, es: List<&2, EqHyp<env>>, sqs: List<&2, QExpr>) -> QExpr:
  QAdd{QC{k0}, QAdd{LeHyp.expr(env, ls), QAdd{Sq.expr(sqs), EqHyp.expr(env, es)}}}

def Farkas.eval_nonneg(+env: QEnv(), +k0: B.Q, hk0: B.Q.nonneg(k0), +ls: List<&2, LeHyp<env>>, +es: List<&2, EqHyp<env>>, +sqs: List<&2, QExpr>) -> B.Q.nonneg(evalQ(env, Farkas.cert(env, k0, ls, es, sqs))):
  hL = LeHyp.eval_nonneg(env, ls)
  hS = Sq.eval_nonneg(env, sqs)
  hE = B.Q.le_of_eq(B.Q.zero(), evalQ(env, EqHyp.expr(env, es)), B.Q.eq_sym(evalQ(env, EqHyp.expr(env, es)), B.Q.zero(), EqHyp.eval_zero(env, es)))
  hSE = B.Q.add_nonneg(evalQ(env, Sq.expr(sqs)), evalQ(env, EqHyp.expr(env, es)), hS, hE)
  hLSE = B.Q.add_nonneg(evalQ(env, LeHyp.expr(env, ls)), B.Q.add(evalQ(env, Sq.expr(sqs)), evalQ(env, EqHyp.expr(env, es))), hL, hSE)
  B.Q.add_nonneg(k0, B.Q.add(evalQ(env, LeHyp.expr(env, ls)), B.Q.add(evalQ(env, Sq.expr(sqs)), evalQ(env, EqHyp.expr(env, es)))), hk0, hLSE)

def Ring.q_le_farkas(
  +env: QEnv(),
  +lhs: QExpr,
  +rhs: QExpr,
  +k0: B.Q,
  hk0: B.Q.nonneg(k0),
  +ls: List<&2, LeHyp<env>>,
  +es: List<&2, EqHyp<env>>,
  +sqs: List<&2, QExpr>,
  h: {QPoly.is_zero(QPoly.norm(QSub{QSub{rhs, lhs}, Farkas.cert(env, k0, ls, es, sqs)})) == True{} : Bool}
) -> B.Q.le(evalQ(env, lhs), evalQ(env, rhs)):
  +cert = Farkas.cert(env, k0, ls, es, sqs)
  hEq = Ring.q_eq(env, QSub{rhs, lhs}, cert, h)
  hNonneg = B.Q.le_rw(B.Q.zero(), B.Q.zero(), evalQ(env, cert), B.Q.sub(evalQ(env, rhs), evalQ(env, lhs)),
    B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(evalQ(env, rhs), evalQ(env, lhs)), evalQ(env, cert), hEq),
    Farkas.eval_nonneg(env, k0, hk0, ls, es, sqs))
  B.Q.le_of_nonneg_sub(evalQ(env, lhs), evalQ(env, rhs), hNonneg)

type LtHyp<-env: QEnv()> is Data:
  LtHyp{w: QExpr, hw: B.Q.pos(evalQ(env, w)), lhs: QExpr, rhs: QExpr, pf: B.Q.lt(evalQ(env, lhs), evalQ(env, rhs))}

def LtHyp.const(-env: QEnv(), c: B.Q, hc: B.Q.pos(c)) -> LtHyp<env>:
  LtHyp{QC{B.Q.one()}, B.Q.lt_of_dec(B.Q.zero(), B.Q.one(), {==}), QC{B.Q.zero()}, QC{c}, hc}

def LtHyp.pos_expr(-env: QEnv(), e: QExpr, hp: B.Q.pos(evalQ(env, e))) -> LtHyp<env>:
  LtHyp{QC{B.Q.one()}, B.Q.lt_of_dec(B.Q.zero(), B.Q.one(), {==}), QC{B.Q.zero()}, e, hp}

def LtHyp.expr(-env: QEnv(), lt: LtHyp<env>) -> QExpr:
  LtHyp{w, _, lhs, rhs, _} = lt
  QMul{w, QSub{rhs, lhs}}

def LtHyp.eval_pos(+env: QEnv(), lt: LtHyp<env>) -> B.Q.pos(evalQ(env, LtHyp.expr(env, lt))):
  LtHyp{+w, hw, +lhs, +rhs, pf} = lt
  B.Q.pos_mul_pos(evalQ(env, w), B.Q.sub(evalQ(env, rhs), evalQ(env, lhs)), hw, B.Q.pos_sub_of_lt(evalQ(env, lhs), evalQ(env, rhs), pf))

def Farkas.strict_cert(-env: QEnv(), lt: LtHyp<env>, k0: B.Q, ls: List<&2, LeHyp<env>>, es: List<&2, EqHyp<env>>, sqs: List<&2, QExpr>) -> QExpr:
  QAdd{LtHyp.expr(env, lt), Farkas.cert(env, k0, ls, es, sqs)}

def Farkas.strict_eval_pos(+env: QEnv(), +lt: LtHyp<env>, +k0: B.Q, hk0: B.Q.nonneg(k0), +ls: List<&2, LeHyp<env>>, +es: List<&2, EqHyp<env>>, +sqs: List<&2, QExpr>) -> B.Q.pos(evalQ(env, Farkas.strict_cert(env, lt, k0, ls, es, sqs))):
  B.Q.pos_add_nonneg(evalQ(env, LtHyp.expr(env, lt)), evalQ(env, Farkas.cert(env, k0, ls, es, sqs)),
    LtHyp.eval_pos(env, lt), Farkas.eval_nonneg(env, k0, hk0, ls, es, sqs))

def Ring.q_lt_farkas(
  +env: QEnv(),
  +lhs: QExpr,
  +rhs: QExpr,
  +lt: LtHyp<env>,
  +k0: B.Q,
  hk0: B.Q.nonneg(k0),
  +ls: List<&2, LeHyp<env>>,
  +es: List<&2, EqHyp<env>>,
  +sqs: List<&2, QExpr>,
  h: {QPoly.is_zero(QPoly.norm(QSub{QSub{rhs, lhs}, Farkas.strict_cert(env, lt, k0, ls, es, sqs)})) == True{} : Bool}
) -> B.Q.lt(evalQ(env, lhs), evalQ(env, rhs)):
  +cert = Farkas.strict_cert(env, lt, k0, ls, es, sqs)
  hEq = Ring.q_eq(env, QSub{rhs, lhs}, cert, h)
  hPos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), evalQ(env, cert), B.Q.sub(evalQ(env, rhs), evalQ(env, lhs)),
    B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(evalQ(env, rhs), evalQ(env, lhs)), evalQ(env, cert), hEq),
    Farkas.strict_eval_pos(env, lt, k0, hk0, ls, es, sqs))
  B.Q.lt_of_pos_sub(evalQ(env, lhs), evalQ(env, rhs), hPos)

def Ring.q_refute(
  +env: QEnv(),
  +lt: LtHyp<env>,
  +k0: B.Q,
  hk0: B.Q.nonneg(k0),
  +ls: List<&2, LeHyp<env>>,
  +es: List<&2, EqHyp<env>>,
  +sqs: List<&2, QExpr>,
  h: {QPoly.is_zero(QPoly.norm(Farkas.strict_cert(env, lt, k0, ls, es, sqs))) == True{} : Bool}
) -> Empty:
  +cert = Farkas.strict_cert(env, lt, k0, ls, es, sqs)
  hPos = Farkas.strict_eval_pos(env, lt, k0, hk0, ls, es, sqs)
  hZ = Ring.q_zero(env, cert, h)
  B.Q.lt_not_le(B.Q.zero(), evalQ(env, cert), hPos, B.Q.le_of_eq(evalQ(env, cert), B.Q.zero(), hZ))

# ----------------------------------------------------------------------------
# 8. 4D Hurwitz Quaternion Reflective Lifting (`HExpr`, `Ring.h_eq`)
# ----------------------------------------------------------------------------

type HExpr is Data:
  HExpr{w: QExpr, x: QExpr, y: QExpr, z: QExpr}

def HExpr.w(q: HExpr) -> QExpr:
  HExpr{w, _, _, _} = q
  w

def HExpr.x(q: HExpr) -> QExpr:
  HExpr{_, x, _, _} = q
  x

def HExpr.y(q: HExpr) -> QExpr:
  HExpr{_, _, y, _} = q
  y

def HExpr.z(q: HExpr) -> QExpr:
  HExpr{_, _, _, z} = q
  z

def HExpr.zero() -> HExpr: HExpr{QC{B.Q.zero()}, QC{B.Q.zero()}, QC{B.Q.zero()}, QC{B.Q.zero()}}
def HExpr.one() -> HExpr: HExpr{QC{B.Q.one()}, QC{B.Q.zero()}, QC{B.Q.zero()}, QC{B.Q.zero()}}
def HExpr.i() -> HExpr: HExpr{QC{B.Q.zero()}, QC{B.Q.one()}, QC{B.Q.zero()}, QC{B.Q.zero()}}
def HExpr.j() -> HExpr: HExpr{QC{B.Q.zero()}, QC{B.Q.zero()}, QC{B.Q.one()}, QC{B.Q.zero()}}
def HExpr.k() -> HExpr: HExpr{QC{B.Q.zero()}, QC{B.Q.zero()}, QC{B.Q.zero()}, QC{B.Q.one()}}
def HExpr.vars(iw: U32, ix: U32, iy: U32, iz: U32) -> HExpr: HExpr{QV{iw}, QV{ix}, QV{iy}, QV{iz}}

def HExpr.add(a: HExpr, b: HExpr) -> HExpr:
  HExpr{aw, ax, ay, az} = a
  HExpr{bw, bx, by, bz} = b
  HExpr{QAdd{aw, bw}, QAdd{ax, bx}, QAdd{ay, by}, QAdd{az, bz}}

def HExpr.neg(q: HExpr) -> HExpr:
  HExpr{w, x, y, z} = q
  HExpr{QNeg{w}, QNeg{x}, QNeg{y}, QNeg{z}}

def HExpr.sub(a: HExpr, b: HExpr) -> HExpr:
  HExpr{aw, ax, ay, az} = a
  HExpr{bw, bx, by, bz} = b
  HExpr{QSub{aw, bw}, QSub{ax, bx}, QSub{ay, by}, QSub{az, bz}}

def HExpr.scale(+s: QExpr, q: HExpr) -> HExpr:
  HExpr{w, x, y, z} = q
  HExpr{QMul{s, w}, QMul{s, x}, QMul{s, y}, QMul{s, z}}

def HExpr.conj(q: HExpr) -> HExpr:
  HExpr{w, x, y, z} = q
  HExpr{w, QNeg{x}, QNeg{y}, QNeg{z}}

def HExpr.mul(+a: HExpr, +b: HExpr) -> HExpr:
  HExpr{aw, ax, ay, az} = a
  HExpr{bw, bx, by, bz} = b
  HExpr{
    QSub{QSub{QSub{QMul{aw, bw}, QMul{ax, bx}}, QMul{ay, by}}, QMul{az, bz}},
    QSub{QAdd{QAdd{QMul{aw, bx}, QMul{ax, bw}}, QMul{ay, bz}}, QMul{az, by}},
    QAdd{QSub{QAdd{QMul{aw, by}, QMul{ay, bw}}, QMul{ax, bz}}, QMul{az, bx}},
    QSub{QAdd{QAdd{QMul{aw, bz}, QMul{az, bw}}, QMul{ax, by}}, QMul{ay, bx}}
  }

def HExpr.comm(+a: HExpr, +b: HExpr) -> HExpr:
  HExpr.sub(HExpr.mul(a, b), HExpr.mul(b, a))

def HExpr.dot3(a: HExpr, b: HExpr) -> QExpr:
  HExpr{_, ax, ay, az} = a
  HExpr{_, bx, by, bz} = b
  QAdd{QMul{ax, bx}, QAdd{QMul{ay, by}, QMul{az, bz}}}

def HExpr.norm_sq(+q: HExpr) -> QExpr:
  HExpr{w, x, y, z} = q
  QAdd{QAdd{QMul{w, w}, QMul{x, x}}, QAdd{QMul{y, y}, QMul{z, z}}}

def HExpr.wilson(q: HExpr) -> QExpr:
  QSub{QC{B.Q.one()}, HExpr.w(q)}

def evalH(+env: QEnv(), q: HExpr) -> B.HQ:
  HExpr{w, x, y, z} = q
  B.HQ{evalQ(env, w), evalQ(env, x), evalQ(env, y), evalQ(env, z)}

def Ring.h_eq(
  +env: QEnv(),
  +ea: HExpr,
  +eb: HExpr,
  +hsw: List<&2, EqHyp<env>>,
  +hsx: List<&2, EqHyp<env>>,
  +hsy: List<&2, EqHyp<env>>,
  +hsz: List<&2, EqHyp<env>>,
  hw: {QPoly.is_zero(QPoly.norm(QSub{QSub{HExpr.w(ea), HExpr.w(eb)}, EqHyp.expr(env, hsw)})) == True{} : Bool},
  hx: {QPoly.is_zero(QPoly.norm(QSub{QSub{HExpr.x(ea), HExpr.x(eb)}, EqHyp.expr(env, hsx)})) == True{} : Bool},
  hy: {QPoly.is_zero(QPoly.norm(QSub{QSub{HExpr.y(ea), HExpr.y(eb)}, EqHyp.expr(env, hsy)})) == True{} : Bool},
  hz: {QPoly.is_zero(QPoly.norm(QSub{QSub{HExpr.z(ea), HExpr.z(eb)}, EqHyp.expr(env, hsz)})) == True{} : Bool}
) -> B.HQ.eq(evalH(env, ea), evalH(env, eb)):
  match ea eb hw hx hy hz:
    case HExpr{aw, ax, ay, az} HExpr{bw, bx, by, bz} hw hx hy hz:
      B.AndIntro{
        Ring.q_eq_ideal(env, aw, bw, hsw, hw),
        B.AndIntro{
          Ring.q_eq_ideal(env, ax, bx, hsx, hx),
          B.AndIntro{
            Ring.q_eq_ideal(env, ay, by, hsy, hy),
            Ring.q_eq_ideal(env, az, bz, hsz, hz)}}}

def Ring.h_eq_lift(
  +a: B.HQ,
  +b: B.HQ,
  hw: B.Q.eq(B.HQ.w(a), B.HQ.w(b)),
  hx: B.Q.eq(B.HQ.x(a), B.HQ.x(b)),
  hy: B.Q.eq(B.HQ.y(a), B.HQ.y(b)),
  hz: B.Q.eq(B.HQ.z(a), B.HQ.z(b))
) -> B.HQ.eq(a, b):
  B.AndIntro{hw, B.AndIntro{hx, B.AndIntro{hy, hz}}}
