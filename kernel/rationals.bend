import Base

# ============================================================================
# Theory of N — Stage 0 Verified Arithmetic & Logic Substrate (`n/base.bend`)
#
# Built directly on Bend 2 (`Base`): ZERO axioms, ZERO `?TODO`, mandatory
# termination. Provides:
#   1. Logic combinators (`Not`, `PAnd`, `POr`, `PEx`, `Eq.subst`, `Bool` helpers)
#   2. Exact arbitrary-precision binary naturals (`Pos`, `BNat`) with full
#      commutative semiring, order, cancellation, and decidability proofs
#   3. Constructive integers (`Z`), exact rationals (`Q`), positive rationals
#      (`PosQ`), complex rationals (`CQ`), and 4D Hurwitz quaternions (`HQ`)
#      — ALL with `Data`-kinded equality/order proofs (`+h` freely reusable!)
#   4. The Universal Law of Time (`Governed`, `erased`, `Equilibrium`, `Flow`,
#      `StrictFlow`, `NoFlow`, `Apart`)
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Logic & Proof Combinators
# ----------------------------------------------------------------------------

def Not(P: Type) -> Type:
  P -> Empty

def Bool.true_type(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def Bool.true_ne_false(h: {True{} == False{} : Bool}) -> Empty:
  %h : Bool.true_type(_)
  Unit{}

def Bool.false_ne_true(h: {False{} == True{} : Bool}) -> Empty:
  Bool.true_ne_false(Equal.sym(Bool, False{}, True{}, h))

def Empty.elim(-A: Type, e: Empty) -> A:
  match e:

def Eq.subst(-A: Type, -P: A -> Type, -a: A, -b: A, e: {a == b : A}, pa: P(a)) -> P(b):
  %e : P(_)
  pa

def Bool.and_intro(+a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a ha:
    case True{} ha:
      hb
    case False{} ha:
      Empty.elim({Bool.and(False{}, b) == True{} : Bool}, Bool.false_ne_true(ha))

def Bool.and_left(+a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a h:
    case True{} h:
      {==}
    case False{} h:
      Empty.elim({False{} == True{} : Bool}, Bool.false_ne_true(h))

def Bool.and_right(+a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a h:
    case True{} h:
      h
    case False{} h:
      Empty.elim({b == True{} : Bool}, Bool.false_ne_true(h))

def Bool.split(-P: Bool -> Type, +b: Bool,
  t: @+h: {b == True{} : Bool} -> P(True{}),
  f: @+h: {b == False{} : Bool} -> P(False{})) -> P(b):
  match b t f:
    case True{} t _: t({==})
    case False{} _ f: f({==})

def split_bool(-P: Bool -> Type, +b: Bool,
  t: @+h: {b == True{} : Bool} -> P(True{}),
  f: @+h: {b == False{} : Bool} -> P(False{})) -> P(b):
  Bool.split(P, b, t, f)

def Bool.not_false_imp_true(+b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b h:
    case True{} _: {==}
    case False{} h0: Empty.elim({False{} == True{} : Bool}, Bool.true_ne_false(h0))

def Bool.not_true_imp_false(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b h:
    case True{} h0: Empty.elim({True{} == False{} : Bool}, Bool.false_ne_true(h0))
    case False{} _: {==}

def Bool.false_of_not_true(+b: Bool, h: Not({b == True{} : Bool})) -> {b == False{} : Bool}:
  match b h:
    case True{} h0: Empty.elim({True{} == False{} : Bool}, h0({==}))
    case False{} _: {==}

def Bool.eq_of_iff.go(b1: Bool, b2: Bool,
  h1: {b1 == True{} : Bool} -> {b2 == True{} : Bool},
  h2: {b2 == True{} : Bool} -> {b1 == True{} : Bool}) -> {b1 == b2 : Bool}:
  match b1 b2 h1 h2:
    case True{} True{} _ _: {==}
    case False{} False{} _ _: {==}
    case True{} False{} f _: Equal.sym(Bool, False{}, True{}, f({==}))
    case False{} True{} _ g: g({==})

def Bool.eq_of_iff(+b1: Bool, +b2: Bool,
  h1: {b1 == True{} : Bool} -> {b2 == True{} : Bool},
  h2: {b2 == True{} : Bool} -> {b1 == True{} : Bool}) -> {b1 == b2 : Bool}:
  Bool.eq_of_iff.go(b1, b2, h1, h2)

def Bool.not_not(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def Cmp.choose(-A: Type, c: Cmp, lt: A, eq: A, gt: A) -> A:
  match c:
    case LT{}:
      lt
    case EQ{}:
      eq
    case GT{}:
      gt

type PEx<a, b, -A: Kind(a), -P: @-x: A -> Kind(b)> is Kind(a <&> b):
  ExIntro{w: A, proof: P(w)}

type PAnd<a, b, -A: Kind(a), -B: Kind(b)> is Kind(a <&> b):
  AndIntro{fst: A, snd: B}

def PAnd.fst(a, b, -A: Kind(a), -B: Kind(b), p: PAnd<a, b, A, B>) -> A:
  match p:
    case AndIntro{x, _}:
      x

def PAnd.snd(a, b, -A: Kind(a), -B: Kind(b), p: PAnd<a, b, A, B>) -> B:
  match p:
    case AndIntro{_, y}:
      y

type POr<a, b, -A: Kind(a), -B: Kind(b)> is Kind(a <&> b):
  OrL{val: A}
  OrR{val: B}

# ----------------------------------------------------------------------------
# 2. Exact Arbitrary-Precision Binary Positives (`Pos`)
# ----------------------------------------------------------------------------

type Pos is Data:
  P1{}
  P0{p: Pos}
  PI{p: Pos}

def Pos.one() -> Pos: P1{}
def Pos.two() -> Pos: P0{P1{}}
def Pos.three() -> Pos: PI{P1{}}
def Pos.four() -> Pos: P0{P0{P1{}}}
def Pos.five() -> Pos: PI{P0{P1{}}}
def Pos.six() -> Pos: P0{PI{P1{}}}
def Pos.seven() -> Pos: PI{PI{P1{}}}
def Pos.eight() -> Pos: P0{P0{P0{P1{}}}}
def Pos.nine() -> Pos: PI{P0{P0{P1{}}}}
def Pos.ten() -> Pos: P0{PI{P0{P1{}}}}
def Pos.twelve() -> Pos: P0{P0{PI{P1{}}}}
def Pos.fifteen() -> Pos: PI{PI{PI{P1{}}}}
def Pos.thirty() -> Pos: P0{PI{PI{PI{P1{}}}}}
def Pos.fortyfive() -> Pos: PI{P0{PI{PI{P0{P1{}}}}}}

def Pos.succ(p: Pos) -> Pos:
  match p:
    case P1{}:
      P0{P1{}}
    case P0{q}:
      PI{q}
    case PI{q}:
      P0{Pos.succ(q)}

def Pos.add(a: Pos, b: Pos) -> Pos:
  match a b:
    case P1{} b:
      Pos.succ(b)
    case P0{p} P1{}:
      PI{p}
    case PI{p} P1{}:
      P0{Pos.succ(p)}
    case P0{p} P0{q}:
      P0{Pos.add(p, q)}
    case P0{p} PI{q}:
      PI{Pos.add(p, q)}
    case PI{p} P0{q}:
      PI{Pos.add(p, q)}
    case PI{p} PI{q}:
      P0{Pos.succ(Pos.add(p, q))}

def Pos.mul(a: Pos, +b: Pos) -> Pos:
  match a:
    case P1{}:
      b
    case P0{p}:
      P0{Pos.mul(p, b)}
    case PI{p}:
      Pos.add(b, P0{Pos.mul(p, b)})

def Pos.is_eq(a: Pos, b: Pos) -> Bool:
  match a b:
    case P1{} P1{}:
      True{}
    case P0{p} P0{q}:
      Pos.is_eq(p, q)
    case PI{p} PI{q}:
      Pos.is_eq(p, q)
    case _ _:
      False{}

def Pos.of_nat_succ(n: Nat) -> Pos:
  match n:
    case 0n:
      P1{}
    case 1n+p:
      Pos.succ(Pos.of_nat_succ(p))

# --- Core Algebraic Laws of `Pos` ---

law Pos.add_one_r:
  for a: Pos
  {Pos.add(a, P1{}) == Pos.succ(a) : Pos}

def Pos.add_one_r(a):
  match a:
    case P1{}:
      {==}
    case P0{p}:
      {==}
    case PI{p}:
      {==}

law Pos.add_succ_l:
  for a: Pos
  for b: Pos
  {Pos.add(Pos.succ(a), b) == Pos.succ(Pos.add(a, b)) : Pos}

def Pos.add_succ_l(a, b):
  match a b:
    case P1{} P1{}:
      {==}
    case P1{} P0{q}:
      {==}
    case P1{} PI{q}:
      {==}
    case P0{p} P1{}:
      {==}
    case P0{p} P0{q}:
      {==}
    case P0{p} PI{q}:
      {==}
    case PI{p} P1{}:
      {==}
    case PI{p} P0{q}:
      %Equal.sym(Pos, Pos.add(Pos.succ(p), q), Pos.succ(Pos.add(p, q)), Pos.add_succ_l(p, q)) : {P0{_} == P0{Pos.succ(Pos.add(p, q))} : Pos}
      {==}
    case PI{p} PI{q}:
      %Equal.sym(Pos, Pos.add(Pos.succ(p), q), Pos.succ(Pos.add(p, q)), Pos.add_succ_l(p, q)) : {PI{_} == PI{Pos.succ(Pos.add(p, q))} : Pos}
      {==}

law Pos.add_comm:
  for a: Pos
  for b: Pos
  {Pos.add(a, b) == Pos.add(b, a) : Pos}

def Pos.add_comm(a, b):
  match a b:
    case P1{} P1{}:
      {==}
    case P1{} P0{q}:
      {==}
    case P1{} PI{q}:
      {==}
    case P0{p} P1{}:
      {==}
    case PI{p} P1{}:
      {==}
    case P0{p} P0{q}:
      %Pos.add_comm(p, q) : {P0{Pos.add(p, q)} == P0{_} : Pos}
      {==}
    case P0{p} PI{q}:
      %Pos.add_comm(p, q) : {PI{Pos.add(p, q)} == PI{_} : Pos}
      {==}
    case PI{p} P0{q}:
      %Pos.add_comm(p, q) : {PI{Pos.add(p, q)} == PI{_} : Pos}
      {==}
    case PI{p} PI{q}:
      %Pos.add_comm(p, q) : {P0{Pos.succ(Pos.add(p, q))} == P0{Pos.succ(_)} : Pos}
      {==}

law Pos.add_succ_r:
  for +a: Pos
  for +b: Pos
  {Pos.add(a, Pos.succ(b)) == Pos.succ(Pos.add(a, b)) : Pos}

def Pos.add_succ_r(a, b):
  %Pos.add_comm(Pos.succ(b), a) : {_ == Pos.succ(Pos.add(a, b)) : Pos}
  %Pos.add_comm(b, a) : {Pos.add(Pos.succ(b), a) == Pos.succ(_) : Pos}
  Pos.add_succ_l(b, a)

law Pos.add_assoc:
  for +a: Pos
  for +b: Pos
  for +c: Pos
  {Pos.add(Pos.add(a, b), c) == Pos.add(a, Pos.add(b, c)) : Pos}

def Pos.add_assoc(a, b, c):
  match a b c:
    case P1{} b c:
      Pos.add_succ_l(b, c)
    case P0{p} P1{} c:
      match c:
        case P1{}:
          %Pos.add_one_r(p) : {P0{_} == P0{Pos.add(p, P1{})} : Pos}
          {==}
        case P0{r}:
          {==}
        case PI{r}:
          %Equal.sym(Pos, Pos.add(p, Pos.succ(r)), Pos.succ(Pos.add(p, r)), Pos.add_succ_r(p, r)) : {P0{Pos.succ(Pos.add(p, r))} == P0{_} : Pos}
          {==}
    case PI{p} P1{} c:
      match c:
        case P1{}:
          %Pos.add_one_r(p) : {PI{_} == PI{Pos.add(p, P1{})} : Pos}
          {==}
        case P0{r}:
          %Equal.sym(Pos, Pos.add(Pos.succ(p), r), Pos.succ(Pos.add(p, r)), Pos.add_succ_l(p, r)) : {P0{_} == P0{Pos.succ(Pos.add(p, r))} : Pos}
          {==}
        case PI{r}:
          %Equal.sym(Pos, Pos.add(Pos.succ(p), r), Pos.succ(Pos.add(p, r)), Pos.add_succ_l(p, r)) : {PI{_} == PI{Pos.add(p, Pos.succ(r))} : Pos}
          %Equal.sym(Pos, Pos.add(p, Pos.succ(r)), Pos.succ(Pos.add(p, r)), Pos.add_succ_r(p, r)) : {PI{Pos.succ(Pos.add(p, r))} == PI{_} : Pos}
          {==}
    case P0{p} P0{q} P1{}:
      {==}
    case P0{p} PI{q} P1{}:
      %Equal.sym(Pos, Pos.add(p, Pos.succ(q)), Pos.succ(Pos.add(p, q)), Pos.add_succ_r(p, q)) : {P0{Pos.succ(Pos.add(p, q))} == P0{_} : Pos}
      {==}
    case PI{p} P0{q} P1{}:
      {==}
    case PI{p} PI{q} P1{}:
      %Equal.sym(Pos, Pos.add(p, Pos.succ(q)), Pos.succ(Pos.add(p, q)), Pos.add_succ_r(p, q)) : {PI{Pos.succ(Pos.add(p, q))} == PI{_} : Pos}
      {==}
    case P0{p} P0{q} P0{r}:
      %Pos.add_assoc(p, q, r) : {P0{Pos.add(Pos.add(p, q), r)} == P0{_} : Pos}
      {==}
    case P0{p} P0{q} PI{r}:
      %Pos.add_assoc(p, q, r) : {PI{Pos.add(Pos.add(p, q), r)} == PI{_} : Pos}
      {==}
    case P0{p} PI{q} P0{r}:
      %Pos.add_assoc(p, q, r) : {PI{Pos.add(Pos.add(p, q), r)} == PI{_} : Pos}
      {==}
    case P0{p} PI{q} PI{r}:
      %Equal.sym(Pos, Pos.add(p, Pos.succ(Pos.add(q, r))), Pos.succ(Pos.add(p, Pos.add(q, r))), Pos.add_succ_r(p, Pos.add(q, r))) : {P0{Pos.succ(Pos.add(Pos.add(p, q), r))} == P0{_} : Pos}
      %Pos.add_assoc(p, q, r) : {P0{Pos.succ(Pos.add(Pos.add(p, q), r))} == P0{Pos.succ(_)} : Pos}
      {==}
    case PI{p} P0{q} P0{r}:
      %Pos.add_assoc(p, q, r) : {PI{Pos.add(Pos.add(p, q), r)} == PI{_} : Pos}
      {==}
    case PI{p} P0{q} PI{r}:
      %Pos.add_assoc(p, q, r) : {P0{Pos.succ(Pos.add(Pos.add(p, q), r))} == P0{Pos.succ(_)} : Pos}
      {==}
    case PI{p} PI{q} P0{r}:
      %Equal.sym(Pos, Pos.add(Pos.succ(Pos.add(p, q)), r), Pos.succ(Pos.add(Pos.add(p, q), r)), Pos.add_succ_l(Pos.add(p, q), r)) : {P0{_} == P0{Pos.succ(Pos.add(p, Pos.add(q, r)))} : Pos}
      %Pos.add_assoc(p, q, r) : {P0{Pos.succ(Pos.add(Pos.add(p, q), r))} == P0{Pos.succ(_)} : Pos}
      {==}
    case PI{p} PI{q} PI{r}:
      %Equal.sym(Pos, Pos.add(Pos.succ(Pos.add(p, q)), r), Pos.succ(Pos.add(Pos.add(p, q), r)), Pos.add_succ_l(Pos.add(p, q), r)) : {PI{_} == PI{Pos.add(p, Pos.succ(Pos.add(q, r)))} : Pos}
      %Equal.sym(Pos, Pos.add(p, Pos.succ(Pos.add(q, r))), Pos.succ(Pos.add(p, Pos.add(q, r))), Pos.add_succ_r(p, Pos.add(q, r))) : {PI{Pos.succ(Pos.add(Pos.add(p, q), r))} == PI{_} : Pos}
      %Pos.add_assoc(p, q, r) : {PI{Pos.succ(Pos.add(Pos.add(p, q), r))} == PI{Pos.succ(_)} : Pos}
      {==}

law Pos.mul_one_r:
  for a: Pos
  {Pos.mul(a, P1{}) == a : Pos}

def Pos.mul_one_r(a):
  match a:
    case P1{}:
      {==}
    case P0{p}:
      %Pos.mul_one_r(p) : {P0{Pos.mul(p, P1{})} == P0{_} : Pos}
      {==}
    case PI{p}:
      %Pos.mul_one_r(p) : {Pos.succ(P0{Pos.mul(p, P1{})}) == Pos.succ(P0{_}) : Pos}
      {==}

law Pos.mul_double_r:
  for a: Pos
  for +b: Pos
  {Pos.mul(a, P0{b}) == P0{Pos.mul(a, b)} : Pos}

def Pos.mul_double_r(a, b):
  match a:
    case P1{}:
      {==}
    case P0{p}:
      %Pos.mul_double_r(p, b) : {P0{Pos.mul(p, P0{b})} == P0{_} : Pos}
      {==}
    case PI{p}:
      %Equal.sym(Pos, Pos.mul(p, P0{b}), P0{Pos.mul(p, b)}, Pos.mul_double_r(p, b)) : {Pos.add(P0{b}, P0{_}) == P0{Pos.add(b, P0{Pos.mul(p, b)})} : Pos}
      {==}

law Pos.mul_add_r:
  for +a: Pos
  for +b: Pos
  for +c: Pos
  {Pos.mul(a, Pos.add(b, c)) == Pos.add(Pos.mul(a, b), Pos.mul(a, c)) : Pos}

def Pos.mul_add_r(a, b, c):
  match a:
    case P1{}:
      {==}
    case P0{p}:
      %Equal.sym(Pos, Pos.mul(p, Pos.add(b, c)), Pos.add(Pos.mul(p, b), Pos.mul(p, c)), Pos.mul_add_r(p, b, c)) : {P0{_} == P0{Pos.add(Pos.mul(p, b), Pos.mul(p, c))} : Pos}
      {==}
    case PI{p}:
      +mb = Pos.mul(p, b)
      +mc = Pos.mul(p, c)
      %Equal.sym(Pos, Pos.mul(p, Pos.add(b, c)), Pos.add(mb, mc), Pos.mul_add_r(p, b, c)) : {Pos.add(Pos.add(b, c), P0{_}) == Pos.add(Pos.add(b, P0{mb}), Pos.add(c, P0{mc})) : Pos}
      %Equal.sym(Pos, Pos.add(Pos.add(b, c), Pos.add(P0{mb}, P0{mc})), Pos.add(b, Pos.add(c, Pos.add(P0{mb}, P0{mc}))), Pos.add_assoc(b, c, Pos.add(P0{mb}, P0{mc}))) : {_ == Pos.add(Pos.add(b, P0{mb}), Pos.add(c, P0{mc})) : Pos}
      %Equal.sym(Pos, Pos.add(Pos.add(b, P0{mb}), Pos.add(c, P0{mc})), Pos.add(b, Pos.add(P0{mb}, Pos.add(c, P0{mc}))), Pos.add_assoc(b, P0{mb}, Pos.add(c, P0{mc}))) : {Pos.add(b, Pos.add(c, Pos.add(P0{mb}, P0{mc}))) == _ : Pos}
      %Pos.add_assoc(c, P0{mb}, P0{mc}) : {Pos.add(b, _) == Pos.add(b, Pos.add(P0{mb}, Pos.add(c, P0{mc}))) : Pos}
      %Equal.sym(Pos, Pos.add(c, P0{mb}), Pos.add(P0{mb}, c), Pos.add_comm(c, P0{mb})) : {Pos.add(b, Pos.add(_, P0{mc})) == Pos.add(b, Pos.add(P0{mb}, Pos.add(c, P0{mc}))) : Pos}
      %Equal.sym(Pos, Pos.add(Pos.add(P0{mb}, c), P0{mc}), Pos.add(P0{mb}, Pos.add(c, P0{mc})), Pos.add_assoc(P0{mb}, c, P0{mc})) : {Pos.add(b, _) == Pos.add(b, Pos.add(P0{mb}, Pos.add(c, P0{mc}))) : Pos}
      {==}

law Pos.mul_comm:
  for +a: Pos
  for +b: Pos
  {Pos.mul(a, b) == Pos.mul(b, a) : Pos}

def Pos.mul_comm(a, b):
  match a:
    case P1{}:
      Equal.sym(Pos, Pos.mul(b, P1{}), b, Pos.mul_one_r(b))
    case P0{p}:
      %Equal.sym(Pos, Pos.mul(b, P0{p}), P0{Pos.mul(b, p)}, Pos.mul_double_r(b, p)) : {P0{Pos.mul(p, b)} == _ : Pos}
      %Pos.mul_comm(p, b) : {P0{Pos.mul(p, b)} == P0{_} : Pos}
      {==}
    case PI{p}:
      %Equal.sym(Pos, Pos.mul(b, Pos.add(P1{}, P0{p})), Pos.add(Pos.mul(b, P1{}), Pos.mul(b, P0{p})), Pos.mul_add_r(b, P1{}, P0{p})) : {Pos.add(b, P0{Pos.mul(p, b)}) == _ : Pos}
      %Equal.sym(Pos, Pos.mul(b, P1{}), b, Pos.mul_one_r(b)) : {Pos.add(b, P0{Pos.mul(p, b)}) == Pos.add(_, Pos.mul(b, P0{p})) : Pos}
      %Equal.sym(Pos, Pos.mul(b, P0{p}), P0{Pos.mul(b, p)}, Pos.mul_double_r(b, p)) : {Pos.add(b, P0{Pos.mul(p, b)}) == Pos.add(b, _) : Pos}
      %Pos.mul_comm(p, b) : {Pos.add(b, P0{Pos.mul(p, b)}) == Pos.add(b, P0{_}) : Pos}
      {==}

law Pos.mul_add_l:
  for +a: Pos
  for +b: Pos
  for +c: Pos
  {Pos.mul(Pos.add(a, b), c) == Pos.add(Pos.mul(a, c), Pos.mul(b, c)) : Pos}

def Pos.mul_add_l(a, b, c):
  %Equal.sym(Pos, Pos.mul(Pos.add(a, b), c), Pos.mul(c, Pos.add(a, b)), Pos.mul_comm(Pos.add(a, b), c)) : {_ == Pos.add(Pos.mul(a, c), Pos.mul(b, c)) : Pos}
  %Equal.sym(Pos, Pos.mul(c, Pos.add(a, b)), Pos.add(Pos.mul(c, a), Pos.mul(c, b)), Pos.mul_add_r(c, a, b)) : {_ == Pos.add(Pos.mul(a, c), Pos.mul(b, c)) : Pos}
  %Pos.mul_comm(a, c) : {Pos.add(_, Pos.mul(c, b)) == Pos.add(Pos.mul(a, c), Pos.mul(b, c)) : Pos}
  %Pos.mul_comm(b, c) : {Pos.add(Pos.mul(a, c), _) == Pos.add(Pos.mul(a, c), Pos.mul(b, c)) : Pos}
  {==}

law Pos.mul_assoc:
  for +a: Pos
  for +b: Pos
  for +c: Pos
  {Pos.mul(Pos.mul(a, b), c) == Pos.mul(a, Pos.mul(b, c)) : Pos}

def Pos.mul_assoc(a, b, c):
  match a:
    case P1{}:
      {==}
    case P0{p}:
      %Pos.mul_assoc(p, b, c) : {P0{Pos.mul(Pos.mul(p, b), c)} == P0{_} : Pos}
      {==}
    case PI{p}:
      %Equal.sym(Pos, Pos.mul(Pos.add(b, P0{Pos.mul(p, b)}), c), Pos.add(Pos.mul(b, c), Pos.mul(P0{Pos.mul(p, b)}, c)), Pos.mul_add_l(b, P0{Pos.mul(p, b)}, c)) : {_ == Pos.add(Pos.mul(b, c), P0{Pos.mul(p, Pos.mul(b, c))}) : Pos}
      %Pos.mul_assoc(p, b, c) : {Pos.add(Pos.mul(b, c), P0{Pos.mul(Pos.mul(p, b), c)}) == Pos.add(Pos.mul(b, c), P0{_}) : Pos}
      {==}

# Injectivity, Cancellation & Order on `Pos`

def Pos.is_p1(p: Pos) -> Type:
  match p:
    case P1{}:
      Unit
    case P0{_}:
      Empty
    case PI{_}:
      Empty

def Pos.is_p0(p: Pos) -> Type:
  match p:
    case P1{}:
      Empty
    case P0{_}:
      Unit
    case PI{_}:
      Empty

def Pos.is_pi(p: Pos) -> Type:
  match p:
    case P1{}:
      Empty
    case P0{_}:
      Empty
    case PI{_}:
      Unit

def Pos.p1_ne_p0(-p: Pos, h: {P1{} == P0{p} : Pos}) -> Empty:
  %h : Pos.is_p1(_)
  Unit{}

def Pos.p1_ne_pi(-p: Pos, h: {P1{} == PI{p} : Pos}) -> Empty:
  %h : Pos.is_p1(_)
  Unit{}

def Pos.p0_ne_pi(-p: Pos, -q: Pos, h: {P0{p} == PI{q} : Pos}) -> Empty:
  %h : Pos.is_p0(_)
  Unit{}

def Pos.unbit(p: Pos) -> Pos:
  match p:
    case P1{}:
      P1{}
    case P0{q}:
      q
    case PI{q}:
      q

def Pos.p0_inj(-a: Pos, -b: Pos, h: {P0{a} == P0{b} : Pos}) -> {a == b : Pos}:
  Equal.cong(Pos, Pos, Pos.unbit, P0{a}, P0{b}, h)

def Pos.pi_inj(-a: Pos, -b: Pos, h: {PI{a} == PI{b} : Pos}) -> {a == b : Pos}:
  Equal.cong(Pos, Pos, Pos.unbit, PI{a}, PI{b}, h)

def Pos.succ_ne_p1(q: Pos, h: {P1{} == Pos.succ(q) : Pos}) -> Empty:
  match q h:
    case P1{} h:
      Pos.p1_ne_p0(P1{}, h)
    case P0{r} h:
      Pos.p1_ne_pi(r, h)
    case PI{r} h:
      Pos.p1_ne_p0(Pos.succ(r), h)

law Pos.succ_inj:
  for a: Pos
  for b: Pos
  for h: {Pos.succ(a) == Pos.succ(b) : Pos}
  {a == b : Pos}

def Pos.succ_inj(a, b, h):
  match a b h:
    case P1{} P1{} h:
      {==}
    case P1{} P0{q} h:
      Empty.elim({P1{} == P0{q} : Pos}, Pos.p0_ne_pi(P1{}, q, h))
    case P1{} PI{q} h:
      Empty.elim({P1{} == PI{q} : Pos}, Pos.succ_ne_p1(q, Pos.p0_inj(P1{}, Pos.succ(q), h)))
    case P0{p} P1{} h:
      Empty.elim({P0{p} == P1{} : Pos}, Pos.p0_ne_pi(P1{}, p, Equal.sym(Pos, PI{p}, P0{P1{}}, h)))
    case P0{p} P0{q} h:
      %Pos.pi_inj(p, q, h) : {P0{p} == P0{_} : Pos}
      {==}
    case P0{p} PI{q} h:
      Empty.elim({P0{p} == PI{q} : Pos}, Pos.p0_ne_pi(Pos.succ(q), p, Equal.sym(Pos, PI{p}, P0{Pos.succ(q)}, h)))
    case PI{p} P1{} h:
      Empty.elim({PI{p} == P1{} : Pos}, Pos.succ_ne_p1(p, Equal.sym(Pos, Pos.succ(p), P1{}, Pos.p0_inj(Pos.succ(p), P1{}, h))))
    case PI{p} P0{q} h:
      Empty.elim({PI{p} == P0{q} : Pos}, Pos.p0_ne_pi(Pos.succ(p), q, h))
    case PI{p} PI{q} h:
      h2 = Pos.succ_inj(p, q, Pos.p0_inj(Pos.succ(p), Pos.succ(q), h))
      %h2 : {PI{p} == PI{_} : Pos}
      {==}

law Pos.add_ne_self:
  for a: Pos
  for b: Pos
  for h: {Pos.add(a, b) == a : Pos}
  Empty

def Pos.add_ne_self(a, b, h):
  match a b h:
    case P1{} b h:
      Pos.succ_ne_p1(b, Equal.sym(Pos, Pos.succ(b), P1{}, h))
    case P0{p} P1{} h:
      Pos.p0_ne_pi(p, p, Equal.sym(Pos, PI{p}, P0{p}, h))
    case PI{p} P1{} h:
      Pos.p0_ne_pi(Pos.succ(p), p, h)
    case P0{p} P0{q} h:
      Pos.add_ne_self(p, q, Pos.p0_inj(Pos.add(p, q), p, h))
    case P0{p} PI{q} h:
      Pos.p0_ne_pi(p, Pos.add(p, q), Equal.sym(Pos, PI{Pos.add(p, q)}, P0{p}, h))
    case PI{p} P0{q} h:
      Pos.add_ne_self(p, q, Pos.pi_inj(Pos.add(p, q), p, h))
    case PI{p} PI{q} h:
      Pos.p0_ne_pi(Pos.succ(Pos.add(p, q)), p, h)

law Pos.add_cancel_l:
  for +c: Pos
  for +a: Pos
  for +b: Pos
  for h: {Pos.add(c, a) == Pos.add(c, b) : Pos}
  {a == b : Pos}

def Pos.add_cancel_l(c, a, b, h):
  match c a b h:
    case P1{} a b h:
      Pos.succ_inj(a, b, h)
    case P0{r} P1{} P1{} h:
      {==}
    case P0{r} P1{} P0{q} h:
      Empty.elim({P1{} == P0{q} : Pos}, Pos.p0_ne_pi(Pos.add(r, q), r, Equal.sym(Pos, PI{r}, P0{Pos.add(r, q)}, h)))
    case P0{r} P1{} PI{q} h:
      Empty.elim({P1{} == PI{q} : Pos}, Pos.add_ne_self(r, q, Equal.sym(Pos, r, Pos.add(r, q), Pos.pi_inj(r, Pos.add(r, q), h))))
    case P0{r} P0{p} P1{} h:
      Empty.elim({P0{p} == P1{} : Pos}, Pos.p0_ne_pi(Pos.add(r, p), r, h))
    case P0{r} P0{p} P0{q} h:
      %Pos.add_cancel_l(r, p, q, Pos.p0_inj(Pos.add(r, p), Pos.add(r, q), h)) : {P0{p} == P0{_} : Pos}
      {==}
    case P0{r} P0{p} PI{q} h:
      Empty.elim({P0{p} == PI{q} : Pos}, Pos.p0_ne_pi(Pos.add(r, p), Pos.add(r, q), h))
    case P0{r} PI{p} P1{} h:
      Empty.elim({PI{p} == P1{} : Pos}, Pos.add_ne_self(r, p, Pos.pi_inj(Pos.add(r, p), r, h)))
    case P0{r} PI{p} P0{q} h:
      Empty.elim({PI{p} == P0{q} : Pos}, Pos.p0_ne_pi(Pos.add(r, q), Pos.add(r, p), Equal.sym(Pos, PI{Pos.add(r, p)}, P0{Pos.add(r, q)}, h)))
    case P0{r} PI{p} PI{q} h:
      %Pos.add_cancel_l(r, p, q, Pos.pi_inj(Pos.add(r, p), Pos.add(r, q), h)) : {PI{p} == PI{_} : Pos}
      {==}
    case PI{r} P1{} P1{} h:
      {==}
    case PI{r} P1{} P0{q} h:
      Empty.elim({P1{} == P0{q} : Pos}, Pos.p0_ne_pi(Pos.succ(r), Pos.add(r, q), h))
    case PI{r} P1{} PI{q} h:
      h2 = Pos.succ_inj(r, Pos.add(r, q), Pos.p0_inj(Pos.succ(r), Pos.succ(Pos.add(r, q)), h))
      Empty.elim({P1{} == PI{q} : Pos}, Pos.add_ne_self(r, q, Equal.sym(Pos, r, Pos.add(r, q), h2)))
    case PI{r} P0{p} P1{} h:
      Empty.elim({P0{p} == P1{} : Pos}, Pos.p0_ne_pi(Pos.succ(r), Pos.add(r, p), Equal.sym(Pos, PI{Pos.add(r, p)}, P0{Pos.succ(r)}, h)))
    case PI{r} P0{p} P0{q} h:
      %Pos.add_cancel_l(r, p, q, Pos.pi_inj(Pos.add(r, p), Pos.add(r, q), h)) : {P0{p} == P0{_} : Pos}
      {==}
    case PI{r} P0{p} PI{q} h:
      Empty.elim({P0{p} == PI{q} : Pos}, Pos.p0_ne_pi(Pos.succ(Pos.add(r, q)), Pos.add(r, p), Equal.sym(Pos, PI{Pos.add(r, p)}, P0{Pos.succ(Pos.add(r, q))}, h)))
    case PI{r} PI{p} P1{} h:
      h2 = Pos.succ_inj(Pos.add(r, p), r, Pos.p0_inj(Pos.succ(Pos.add(r, p)), Pos.succ(r), h))
      Empty.elim({PI{p} == P1{} : Pos}, Pos.add_ne_self(r, p, h2))
    case PI{r} PI{p} P0{q} h:
      Empty.elim({PI{p} == P0{q} : Pos}, Pos.p0_ne_pi(Pos.succ(Pos.add(r, p)), Pos.add(r, q), h))
    case PI{r} PI{p} PI{q} h:
      h2 = Pos.succ_inj(Pos.add(r, p), Pos.add(r, q), Pos.p0_inj(Pos.succ(Pos.add(r, p)), Pos.succ(Pos.add(r, q)), h))
      %Pos.add_cancel_l(r, p, q, h2) : {PI{p} == PI{_} : Pos}
      {==}

law Pos.add_cancel_r:
  for +c: Pos
  for +a: Pos
  for +b: Pos
  for h: {Pos.add(a, c) == Pos.add(b, c) : Pos}
  {a == b : Pos}

def Pos.add_cancel_r(c, a, b, h):
  h1 = Equal.trans(Pos, Pos.add(c, a), Pos.add(a, c), Pos.add(b, c), Pos.add_comm(c, a), h)
  h2 = Equal.trans(Pos, Pos.add(c, a), Pos.add(b, c), Pos.add(c, b), h1, Pos.add_comm(b, c))
  Pos.add_cancel_l(c, a, b, h2)

law Pos.mul_one_l:
  for a: Pos
  {Pos.mul(P1{}, a) == a : Pos}

def Pos.mul_one_l(a):
  {==}

law Pos.mul4:
  for +a: Pos
  for +b: Pos
  for +c: Pos
  for +d: Pos
  {Pos.mul(Pos.mul(a, b), Pos.mul(c, d)) == Pos.mul(Pos.mul(a, c), Pos.mul(b, d)) : Pos}

def Pos.mul4(a, b, c, d):
  %Equal.sym(Pos, Pos.mul(Pos.mul(a, b), Pos.mul(c, d)), Pos.mul(a, Pos.mul(b, Pos.mul(c, d))), Pos.mul_assoc(a, b, Pos.mul(c, d))) : {_ == Pos.mul(Pos.mul(a, c), Pos.mul(b, d)) : Pos}
  %Equal.sym(Pos, Pos.mul(Pos.mul(a, c), Pos.mul(b, d)), Pos.mul(a, Pos.mul(c, Pos.mul(b, d))), Pos.mul_assoc(a, c, Pos.mul(b, d))) : {Pos.mul(a, Pos.mul(b, Pos.mul(c, d))) == _ : Pos}
  %Pos.mul_assoc(b, c, d) : {Pos.mul(a, _) == Pos.mul(a, Pos.mul(c, Pos.mul(b, d))) : Pos}
  %Equal.sym(Pos, Pos.mul(b, c), Pos.mul(c, b), Pos.mul_comm(b, c)) : {Pos.mul(a, Pos.mul(_, d)) == Pos.mul(a, Pos.mul(c, Pos.mul(b, d))) : Pos}
  %Equal.sym(Pos, Pos.mul(Pos.mul(c, b), d), Pos.mul(c, Pos.mul(b, d)), Pos.mul_assoc(c, b, d)) : {Pos.mul(a, _) == Pos.mul(a, Pos.mul(c, Pos.mul(b, d))) : Pos}
  {==}

def Pos.pred_double(p: Pos) -> Pos:
  match p:
    case P1{}:
      P1{}
    case P0{q}:
      PI{Pos.pred_double(q)}
    case PI{q}:
      PI{P0{q}}

law Pos.succ_pred_double:
  for p: Pos
  {Pos.succ(Pos.pred_double(p)) == P0{p} : Pos}

def Pos.succ_pred_double(p):
  match p:
    case P1{}:
      {==}
    case P0{q}:
      %Pos.succ_pred_double(q) : {P0{Pos.succ(Pos.pred_double(q))} == P0{_} : Pos}
      {==}
    case PI{q}:
      {==}

law Pos.add_pi_pred_double:
  for +a: Pos
  for +k: Pos
  {Pos.add(PI{a}, Pos.pred_double(k)) == P0{Pos.add(a, k)} : Pos}

def Pos.add_pi_pred_double(a, k):
  h1 = Equal.sym(Pos, Pos.add(PI{a}, Pos.succ(Pos.pred_double(k))), Pos.succ(Pos.add(PI{a}, Pos.pred_double(k))), Pos.add_succ_r(PI{a}, Pos.pred_double(k)))
  h2 = Equal.cong(Pos, Pos, t => Pos.add(PI{a}, t), Pos.succ(Pos.pred_double(k)), P0{k}, Pos.succ_pred_double(k))
  h3 = Equal.trans(Pos, Pos.succ(Pos.add(PI{a}, Pos.pred_double(k))), Pos.add(PI{a}, Pos.succ(Pos.pred_double(k))), PI{Pos.add(a, k)}, h1, h2)
  Pos.succ_inj(Pos.add(PI{a}, Pos.pred_double(k)), P0{Pos.add(a, k)}, h3)

def Pos.lt(a: Pos, b: Pos) -> Data:
  PEx<&2, &2, Pos, k => {Pos.add(a, k) == b : Pos}>

def Pos.cmp_cont(a: Pos, b: Pos, c: Cmp) -> Cmp:
  match a b:
    case P1{} P1{}:
      c
    case P1{} P0{_}:
      LT{}
    case P1{} PI{_}:
      LT{}
    case P0{_} P1{}:
      GT{}
    case PI{_} P1{}:
      GT{}
    case P0{p} P0{q}:
      Pos.cmp_cont(p, q, c)
    case P0{p} PI{q}:
      Pos.cmp_cont(p, q, LT{})
    case PI{p} P0{q}:
      Pos.cmp_cont(p, q, GT{})
    case PI{p} PI{q}:
      Pos.cmp_cont(p, q, c)

def Pos.cmp(a: Pos, b: Pos) -> Cmp:
  Pos.cmp_cont(a, b, EQ{})

type Pos.CmpContWitness<-c: Cmp, -a: Pos, -b: Pos> is Data:
  CCLT{p: Pos.lt(a, b), eq: {Pos.cmp_cont(a, b, c) == LT{} : Cmp}}
  CCEQ{p: {a == b : Pos}, eq: {Pos.cmp_cont(a, b, c) == c : Cmp}}
  CCGT{p: Pos.lt(b, a), eq: {Pos.cmp_cont(a, b, c) == GT{} : Cmp}}

def Pos.ccw_p0_p0(-c: Cmp, -p: Pos, -q: Pos, w: Pos.CmpContWitness<c, p, q>) -> Pos.CmpContWitness<c, P0{p}, P0{q}>:
  match w:
    case CCLT{ExIntro{k, e}, eq}:
      CCLT{ExIntro{P0{k}, Equal.cong(Pos, Pos, t => P0{t}, Pos.add(p, k), q, e)}, eq}
    case CCEQ{e, eq}:
      CCEQ{Equal.cong(Pos, Pos, t => P0{t}, p, q, e), eq}
    case CCGT{ExIntro{k, e}, eq}:
      CCGT{ExIntro{P0{k}, Equal.cong(Pos, Pos, t => P0{t}, Pos.add(q, k), p, e)}, eq}

def Pos.ccw_pi_pi(-c: Cmp, -p: Pos, -q: Pos, w: Pos.CmpContWitness<c, p, q>) -> Pos.CmpContWitness<c, PI{p}, PI{q}>:
  match w:
    case CCLT{ExIntro{k, e}, eq}:
      CCLT{ExIntro{P0{k}, Equal.cong(Pos, Pos, t => PI{t}, Pos.add(p, k), q, e)}, eq}
    case CCEQ{e, eq}:
      CCEQ{Equal.cong(Pos, Pos, t => PI{t}, p, q, e), eq}
    case CCGT{ExIntro{k, e}, eq}:
      CCGT{ExIntro{P0{k}, Equal.cong(Pos, Pos, t => PI{t}, Pos.add(q, k), p, e)}, eq}

def Pos.ccw_p0_pi(-c: Cmp, +p: Pos, +q: Pos, w: Pos.CmpContWitness<LT{}, p, q>) -> Pos.CmpContWitness<c, P0{p}, PI{q}>:
  match w:
    case CCLT{ExIntro{k, e}, eq}:
      CCLT{ExIntro{PI{k}, Equal.cong(Pos, Pos, t => PI{t}, Pos.add(p, k), q, e)}, eq}
    case CCEQ{e, eq}:
      CCLT{ExIntro{P1{}, Equal.cong(Pos, Pos, t => PI{t}, p, q, e)}, eq}
    case CCGT{ExIntro{+k, e}, eq}:
      e1 = Pos.add_pi_pred_double(q, k)
      e2 = Equal.cong(Pos, Pos, t => P0{t}, Pos.add(q, k), p, e)
      CCGT{ExIntro{Pos.pred_double(k), Equal.trans(Pos, Pos.add(PI{q}, Pos.pred_double(k)), P0{Pos.add(q, k)}, P0{p}, e1, e2)}, eq}

def Pos.ccw_pi_p0(-c: Cmp, +p: Pos, +q: Pos, w: Pos.CmpContWitness<GT{}, p, q>) -> Pos.CmpContWitness<c, PI{p}, P0{q}>:
  match w:
    case CCLT{ExIntro{+k, e}, eq}:
      e1 = Pos.add_pi_pred_double(p, k)
      e2 = Equal.cong(Pos, Pos, t => P0{t}, Pos.add(p, k), q, e)
      CCLT{ExIntro{Pos.pred_double(k), Equal.trans(Pos, Pos.add(PI{p}, Pos.pred_double(k)), P0{Pos.add(p, k)}, P0{q}, e1, e2)}, eq}
    case CCEQ{e, eq}:
      CCGT{ExIntro{P1{}, Equal.cong(Pos, Pos, t => PI{t}, q, p, Equal.sym(Pos, p, q, e))}, eq}
    case CCGT{ExIntro{k, e}, eq}:
      CCGT{ExIntro{PI{k}, Equal.cong(Pos, Pos, t => PI{t}, Pos.add(q, k), p, e)}, eq}

def Pos.cmp_cont_witness(+a: Pos, +b: Pos, +c: Cmp) -> Pos.CmpContWitness<c, a, b>:
  match a b:
    case P1{} P1{}:
      CCEQ{{==}, {==}}
    case P1{} P0{q}:
      CCLT{ExIntro{Pos.pred_double(q), Pos.succ_pred_double(q)}, {==}}
    case P1{} PI{q}:
      CCLT{ExIntro{P0{q}, {==}}, {==}}
    case P0{p} P1{}:
      CCGT{ExIntro{Pos.pred_double(p), Pos.succ_pred_double(p)}, {==}}
    case PI{p} P1{}:
      CCGT{ExIntro{P0{p}, {==}}, {==}}
    case P0{p} P0{q}:
      Pos.ccw_p0_p0(c, p, q, Pos.cmp_cont_witness(p, q, c))
    case P0{p} PI{q}:
      Pos.ccw_p0_pi(c, p, q, Pos.cmp_cont_witness(p, q, LT{}))
    case PI{p} P0{q}:
      Pos.ccw_pi_p0(c, p, q, Pos.cmp_cont_witness(p, q, GT{}))
    case PI{p} PI{q}:
      Pos.ccw_pi_pi(c, p, q, Pos.cmp_cont_witness(p, q, c))

# ----------------------------------------------------------------------------
# 3. Exact Arbitrary-Precision Binary Naturals (`BNat`)
# ----------------------------------------------------------------------------

type BNat is Data:
  BZ{}
  BP{v: Pos}

def BNat.zero() -> BNat: BZ{}
def BNat.one() -> BNat: BP{P1{}}
def BNat.of_pos(p: Pos) -> BNat: BP{p}

def BNat.succ(a: BNat) -> BNat:
  match a:
    case BZ{}:
      BP{P1{}}
    case BP{p}:
      BP{Pos.succ(p)}

def BNat.add(a: BNat, b: BNat) -> BNat:
  match a b:
    case BZ{} b:
      b
    case BP{p} BZ{}:
      BP{p}
    case BP{p} BP{q}:
      BP{Pos.add(p, q)}

def BNat.mul(a: BNat, +b: BNat) -> BNat:
  match a b:
    case BZ{} _:
      BZ{}
    case BP{_} BZ{}:
      BZ{}
    case BP{p} BP{q}:
      BP{Pos.mul(p, q)}

def BNat.is_eq(a: BNat, b: BNat) -> Bool:
  match a b:
    case BZ{} BZ{}:
      True{}
    case BP{p} BP{q}:
      Cmp.is_eq(Pos.cmp(p, q))
    case _ _:
      False{}

def BNat.dec_le(a: BNat, b: BNat) -> Bool:
  match a b:
    case BZ{} _:
      True{}
    case BP{_} BZ{}:
      False{}
    case BP{p} BP{q}:
      Cmp.is_le(Pos.cmp(p, q))

def BNat.le(a: BNat, b: BNat) -> Data:
  PEx<&2, &2, BNat, k => {BNat.add(a, k) == b : BNat}>

def BNat.lt(a: BNat, b: BNat) -> Data:
  BNat.le(BNat.succ(a), b)

def BNat.is_bz(a: BNat) -> Type:
  match a:
    case BZ{}:
      Unit
    case BP{_}:
      Empty

def BNat.bz_ne_bp(-p: Pos, h: {BZ{} == BP{p} : BNat}) -> Empty:
  %h : BNat.is_bz(_)
  Unit{}

def BNat.unbp(a: BNat) -> Pos:
  match a:
    case BZ{}:
      P1{}
    case BP{p}:
      p

def BNat.bp_inj(-a: Pos, -b: Pos, h: {BP{a} == BP{b} : BNat}) -> {a == b : Pos}:
  Equal.cong(BNat, Pos, BNat.unbp, BP{a}, BP{b}, h)

law BNat.add_zero_l:
  for a: BNat
  {BNat.add(BZ{}, a) == a : BNat}

def BNat.add_zero_l(a):
  {==}

law BNat.add_zero_r:
  for a: BNat
  {BNat.add(a, BZ{}) == a : BNat}

def BNat.add_zero_r(a):
  match a:
    case BZ{}:
      {==}
    case BP{p}:
      {==}

law BNat.add_succ_l:
  for a: BNat
  for b: BNat
  {BNat.add(BNat.succ(a), b) == BNat.succ(BNat.add(a, b)) : BNat}

def BNat.add_succ_l(a, b):
  match a b:
    case BZ{} BZ{}:
      {==}
    case BZ{} BP{q}:
      {==}
    case BP{p} BZ{}:
      {==}
    case BP{p} BP{q}:
      %Equal.sym(Pos, Pos.add(Pos.succ(p), q), Pos.succ(Pos.add(p, q)), Pos.add_succ_l(p, q)) : {BP{_} == BP{Pos.succ(Pos.add(p, q))} : BNat}
      {==}

law BNat.add_comm:
  for a: BNat
  for b: BNat
  {BNat.add(a, b) == BNat.add(b, a) : BNat}

def BNat.add_comm(a, b):
  match a b:
    case BZ{} BZ{}:
      {==}
    case BZ{} BP{q}:
      {==}
    case BP{p} BZ{}:
      {==}
    case BP{p} BP{q}:
      %Pos.add_comm(p, q) : {BP{Pos.add(p, q)} == BP{_} : BNat}
      {==}

law BNat.add_succ_r:
  for +a: BNat
  for +b: BNat
  {BNat.add(a, BNat.succ(b)) == BNat.succ(BNat.add(a, b)) : BNat}

def BNat.add_succ_r(a, b):
  %BNat.add_comm(BNat.succ(b), a) : {_ == BNat.succ(BNat.add(a, b)) : BNat}
  %BNat.add_comm(b, a) : {BNat.add(BNat.succ(b), a) == BNat.succ(_) : BNat}
  BNat.add_succ_l(b, a)

law BNat.add_assoc:
  for +a: BNat
  for +b: BNat
  for +c: BNat
  {BNat.add(BNat.add(a, b), c) == BNat.add(a, BNat.add(b, c)) : BNat}

def BNat.add_assoc(a, b, c):
  match a b c:
    case BZ{} b c:
      {==}
    case BP{p} BZ{} c:
      {==}
    case BP{p} BP{q} BZ{}:
      {==}
    case BP{p} BP{q} BP{r}:
      %Pos.add_assoc(p, q, r) : {BP{Pos.add(Pos.add(p, q), r)} == BP{_} : BNat}
      {==}

law BNat.add4:
  for +a: BNat
  for +b: BNat
  for +c: BNat
  for +d: BNat
  {BNat.add(BNat.add(a, b), BNat.add(c, d)) == BNat.add(BNat.add(a, c), BNat.add(b, d)) : BNat}

def BNat.add4(a, b, c, d):
  %Equal.sym(BNat, BNat.add(BNat.add(a, b), BNat.add(c, d)), BNat.add(a, BNat.add(b, BNat.add(c, d))), BNat.add_assoc(a, b, BNat.add(c, d))) : {_ == BNat.add(BNat.add(a, c), BNat.add(b, d)) : BNat}
  %Equal.sym(BNat, BNat.add(BNat.add(a, c), BNat.add(b, d)), BNat.add(a, BNat.add(c, BNat.add(b, d))), BNat.add_assoc(a, c, BNat.add(b, d))) : {BNat.add(a, BNat.add(b, BNat.add(c, d))) == _ : BNat}
  %BNat.add_assoc(b, c, d) : {BNat.add(a, _) == BNat.add(a, BNat.add(c, BNat.add(b, d))) : BNat}
  %Equal.sym(BNat, BNat.add(b, c), BNat.add(c, b), BNat.add_comm(b, c)) : {BNat.add(a, BNat.add(_, d)) == BNat.add(a, BNat.add(c, BNat.add(b, d))) : BNat}
  %Equal.sym(BNat, BNat.add(BNat.add(c, b), d), BNat.add(c, BNat.add(b, d)), BNat.add_assoc(c, b, d)) : {BNat.add(a, _) == BNat.add(a, BNat.add(c, BNat.add(b, d))) : BNat}
  {==}

law BNat.mul_zero_l:
  for a: BNat
  {BNat.mul(BZ{}, a) == BZ{} : BNat}

def BNat.mul_zero_l(a):
  {==}

law BNat.mul_zero_r:
  for a: BNat
  {BNat.mul(a, BZ{}) == BZ{} : BNat}

def BNat.mul_zero_r(a):
  match a:
    case BZ{}:
      {==}
    case BP{_}:
      {==}

law BNat.mul_one_l:
  for a: BNat
  {BNat.mul(BP{P1{}}, a) == a : BNat}

def BNat.mul_one_l(a):
  match a:
    case BZ{}:
      {==}
    case BP{p}:
      {==}

law BNat.mul_one_r:
  for a: BNat
  {BNat.mul(a, BP{P1{}}) == a : BNat}

def BNat.mul_one_r(a):
  match a:
    case BZ{}:
      {==}
    case BP{p}:
      %Pos.mul_one_r(p) : {BP{Pos.mul(p, P1{})} == BP{_} : BNat}
      {==}

law BNat.mul_comm:
  for +a: BNat
  for +b: BNat
  {BNat.mul(a, b) == BNat.mul(b, a) : BNat}

def BNat.mul_comm(a, b):
  match a b:
    case BZ{} BZ{}:
      {==}
    case BZ{} BP{_}:
      {==}
    case BP{_} BZ{}:
      {==}
    case BP{p} BP{q}:
      %Pos.mul_comm(p, q) : {BP{Pos.mul(p, q)} == BP{_} : BNat}
      {==}

law BNat.mul_assoc:
  for +a: BNat
  for +b: BNat
  for +c: BNat
  {BNat.mul(BNat.mul(a, b), c) == BNat.mul(a, BNat.mul(b, c)) : BNat}

def BNat.mul_assoc(a, b, c):
  match a b c:
    case BZ{} _ _:
      {==}
    case BP{_} BZ{} _:
      {==}
    case BP{_} BP{_} BZ{}:
      {==}
    case BP{p} BP{q} BP{r}:
      %Pos.mul_assoc(p, q, r) : {BP{Pos.mul(Pos.mul(p, q), r)} == BP{_} : BNat}
      {==}

law BNat.mul4:
  for +a: BNat
  for +b: BNat
  for +c: BNat
  for +d: BNat
  {BNat.mul(BNat.mul(a, b), BNat.mul(c, d)) == BNat.mul(BNat.mul(a, c), BNat.mul(b, d)) : BNat}

def BNat.mul4(a, b, c, d):
  %Equal.sym(BNat, BNat.mul(BNat.mul(a, b), BNat.mul(c, d)), BNat.mul(a, BNat.mul(b, BNat.mul(c, d))), BNat.mul_assoc(a, b, BNat.mul(c, d))) : {_ == BNat.mul(BNat.mul(a, c), BNat.mul(b, d)) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.mul(a, c), BNat.mul(b, d)), BNat.mul(a, BNat.mul(c, BNat.mul(b, d))), BNat.mul_assoc(a, c, BNat.mul(b, d))) : {BNat.mul(a, BNat.mul(b, BNat.mul(c, d))) == _ : BNat}
  %BNat.mul_assoc(b, c, d) : {BNat.mul(a, _) == BNat.mul(a, BNat.mul(c, BNat.mul(b, d))) : BNat}
  %Equal.sym(BNat, BNat.mul(b, c), BNat.mul(c, b), BNat.mul_comm(b, c)) : {BNat.mul(a, BNat.mul(_, d)) == BNat.mul(a, BNat.mul(c, BNat.mul(b, d))) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.mul(c, b), d), BNat.mul(c, BNat.mul(b, d)), BNat.mul_assoc(c, b, d)) : {BNat.mul(a, _) == BNat.mul(a, BNat.mul(c, BNat.mul(b, d))) : BNat}
  {==}

law BNat.mul_add_r:
  for +a: BNat
  for +b: BNat
  for +c: BNat
  {BNat.mul(a, BNat.add(b, c)) == BNat.add(BNat.mul(a, b), BNat.mul(a, c)) : BNat}

def BNat.mul_add_r(a, b, c):
  match a b c:
    case BZ{} _ _:
      {==}
    case BP{_} BZ{} BZ{}:
      {==}
    case BP{_} BZ{} BP{_}:
      {==}
    case BP{_} BP{_} BZ{}:
      {==}
    case BP{p} BP{q} BP{r}:
      %Pos.mul_add_r(p, q, r) : {BP{Pos.mul(p, Pos.add(q, r))} == BP{_} : BNat}
      {==}

law BNat.mul_add_l:
  for +a: BNat
  for +b: BNat
  for +c: BNat
  {BNat.mul(BNat.add(a, b), c) == BNat.add(BNat.mul(a, c), BNat.mul(b, c)) : BNat}

def BNat.mul_add_l(a, b, c):
  %Equal.sym(BNat, BNat.mul(BNat.add(a, b), c), BNat.mul(c, BNat.add(a, b)), BNat.mul_comm(BNat.add(a, b), c)) : {_ == BNat.add(BNat.mul(a, c), BNat.mul(b, c)) : BNat}
  %Equal.sym(BNat, BNat.mul(c, BNat.add(a, b)), BNat.add(BNat.mul(c, a), BNat.mul(c, b)), BNat.mul_add_r(c, a, b)) : {_ == BNat.add(BNat.mul(a, c), BNat.mul(b, c)) : BNat}
  %BNat.mul_comm(a, c) : {BNat.add(_, BNat.mul(c, b)) == BNat.add(BNat.mul(a, c), BNat.mul(b, c)) : BNat}
  %BNat.mul_comm(b, c) : {BNat.add(BNat.mul(a, c), _) == BNat.add(BNat.mul(a, c), BNat.mul(b, c)) : BNat}
  {==}

law BNat.add_cancel_l:
  for +c: BNat
  for +a: BNat
  for +b: BNat
  for h: {BNat.add(c, a) == BNat.add(c, b) : BNat}
  {a == b : BNat}

def BNat.add_cancel_l(c, a, b, h):
  match c a b h:
    case BZ{} a b h:
      h
    case BP{_} BZ{} BZ{} h:
      {==}
    case BP{r} BZ{} BP{q} h:
      Empty.elim({BZ{} == BP{q} : BNat}, Pos.add_ne_self(r, q, Equal.sym(Pos, r, Pos.add(r, q), BNat.bp_inj(r, Pos.add(r, q), h))))
    case BP{r} BP{p} BZ{} h:
      Empty.elim({BP{p} == BZ{} : BNat}, Pos.add_ne_self(r, p, BNat.bp_inj(Pos.add(r, p), r, h)))
    case BP{r} BP{p} BP{q} h:
      %Pos.add_cancel_l(r, p, q, BNat.bp_inj(Pos.add(r, p), Pos.add(r, q), h)) : {BP{p} == BP{_} : BNat}
      {==}

law BNat.add_cancel_r:
  for +c: BNat
  for +a: BNat
  for +b: BNat
  for h: {BNat.add(a, c) == BNat.add(b, c) : BNat}
  {a == b : BNat}

def BNat.add_cancel_r(c, a, b, h):
  h1 = Equal.trans(BNat, BNat.add(c, a), BNat.add(a, c), BNat.add(b, c), BNat.add_comm(c, a), h)
  h2 = Equal.trans(BNat, BNat.add(c, a), BNat.add(b, c), BNat.add(c, b), h1, BNat.add_comm(b, c))
  BNat.add_cancel_l(c, a, b, h2)

def BNat.le_rw(-a: BNat, -a2: BNat, -b: BNat, -b2: BNat, ha: {a == a2 : BNat}, hb: {b == b2 : BNat}, h: BNat.le(a, b)) -> BNat.le(a2, b2):
  %ha : BNat.le(_, b2)
  %hb : BNat.le(a, _)
  h

def BNat.lt_rw(-a: BNat, -a2: BNat, -b: BNat, -b2: BNat, ha: {a == a2 : BNat}, hb: {b == b2 : BNat}, h: BNat.lt(a, b)) -> BNat.lt(a2, b2):
  %ha : BNat.lt(_, b2)
  %hb : BNat.lt(a, _)
  h

def BNat.le_refl(+a: BNat) -> BNat.le(a, a):
  ExIntro{BZ{}, BNat.add_zero_r(a)}

def BNat.le_of_eq(+a: BNat, +b: BNat, h: {a == b : BNat}) -> BNat.le(a, b):
  BNat.le_rw(a, a, a, b, {==}, h, BNat.le_refl(a))

def BNat.le_trans(+a: BNat, +b: BNat, +c: BNat, h1: BNat.le(a, b), h2: BNat.le(b, c)) -> BNat.le(a, c):
  ExIntro{+k1, e1} = h1
  ExIntro{+k2, e2} = h2
  s1 = Equal.sym(BNat, BNat.add(BNat.add(a, k1), k2), BNat.add(a, BNat.add(k1, k2)), BNat.add_assoc(a, k1, k2))
  s2 = Equal.cong(BNat, BNat, t => BNat.add(t, k2), BNat.add(a, k1), b, e1)
  ExIntro{BNat.add(k1, k2), Equal.trans(BNat, BNat.add(a, BNat.add(k1, k2)), BNat.add(BNat.add(a, k1), k2), c, s1, Equal.trans(BNat, BNat.add(BNat.add(a, k1), k2), BNat.add(b, k2), c, s2, e2))}

def BNat.add_eq_zero_l(k1: BNat, k2: BNat, h: {BNat.add(k1, k2) == BZ{} : BNat}) -> {k1 == BZ{} : BNat}:
  match k1 k2 h:
    case BZ{} _ _:
      {==}
    case BP{p} BZ{} h:
      Empty.elim({BP{p} == BZ{} : BNat}, BNat.bz_ne_bp(p, Equal.sym(BNat, BP{p}, BZ{}, h)))
    case BP{p} BP{q} h:
      Empty.elim({BP{p} == BZ{} : BNat}, BNat.bz_ne_bp(Pos.add(p, q), Equal.sym(BNat, BP{Pos.add(p, q)}, BZ{}, h)))

def BNat.le_antisymm(+a: BNat, +b: BNat, h1: BNat.le(a, b), h2: BNat.le(b, a)) -> {a == b : BNat}:
  ExIntro{+k1, +e1} = h1
  ExIntro{+k2, e2} = h2
  s1 = Equal.sym(BNat, BNat.add(BNat.add(a, k1), k2), BNat.add(a, BNat.add(k1, k2)), BNat.add_assoc(a, k1, k2))
  s2 = Equal.cong(BNat, BNat, t => BNat.add(t, k2), BNat.add(a, k1), b, e1)
  s3 = Equal.trans(BNat, BNat.add(a, BNat.add(k1, k2)), BNat.add(BNat.add(a, k1), k2), a, s1, Equal.trans(BNat, BNat.add(BNat.add(a, k1), k2), BNat.add(b, k2), a, s2, e2))
  e3 = Equal.trans(BNat, BNat.add(a, BNat.add(k1, k2)), a, BNat.add(a, BZ{}), s3, Equal.sym(BNat, BNat.add(a, BZ{}), a, BNat.add_zero_r(a)))
  e4 = BNat.add_cancel_l(a, BNat.add(k1, k2), BZ{}, e3)
  k1z = BNat.add_eq_zero_l(k1, k2, e4)
  s4 = Equal.sym(BNat, BNat.add(a, BZ{}), a, BNat.add_zero_r(a))
  s5 = Equal.cong(BNat, BNat, t => BNat.add(a, t), BZ{}, k1, Equal.sym(BNat, k1, BZ{}, k1z))
  Equal.trans(BNat, a, BNat.add(a, BZ{}), b, s4, Equal.trans(BNat, BNat.add(a, BZ{}), BNat.add(a, k1), b, s5, e1))

def BNat.le_add_r(+a: BNat, +b: BNat, +c: BNat, h: BNat.le(a, b)) -> BNat.le(BNat.add(a, c), BNat.add(b, c)):
  ExIntro{+k, e} = h
  s1 = BNat.add_assoc(a, c, k)
  s2 = Equal.cong(BNat, BNat, t => BNat.add(a, t), BNat.add(c, k), BNat.add(k, c), BNat.add_comm(c, k))
  s3 = Equal.sym(BNat, BNat.add(BNat.add(a, k), c), BNat.add(a, BNat.add(k, c)), BNat.add_assoc(a, k, c))
  s4 = Equal.cong(BNat, BNat, t => BNat.add(t, c), BNat.add(a, k), b, e)
  ExIntro{k, Equal.trans(BNat, BNat.add(BNat.add(a, c), k), BNat.add(a, BNat.add(c, k)), BNat.add(b, c), s1, Equal.trans(BNat, BNat.add(a, BNat.add(c, k)), BNat.add(a, BNat.add(k, c)), BNat.add(b, c), s2, Equal.trans(BNat, BNat.add(a, BNat.add(k, c)), BNat.add(BNat.add(a, k), c), BNat.add(b, c), s3, s4)))}

def BNat.le_add_l(+a: BNat, +b: BNat, +c: BNat, h: BNat.le(a, b)) -> BNat.le(BNat.add(c, a), BNat.add(c, b)):
  BNat.le_rw(BNat.add(a, c), BNat.add(c, a), BNat.add(b, c), BNat.add(c, b), BNat.add_comm(a, c), BNat.add_comm(b, c), BNat.le_add_r(a, b, c, h))

def BNat.le_add_cancel_r(+a: BNat, +b: BNat, +c: BNat, h: BNat.le(BNat.add(a, c), BNat.add(b, c))) -> BNat.le(a, b):
  ExIntro{+k, e} = h
  s1 = BNat.add_assoc(a, k, c)
  s2 = Equal.cong(BNat, BNat, t => BNat.add(a, t), BNat.add(k, c), BNat.add(c, k), BNat.add_comm(k, c))
  s3 = Equal.sym(BNat, BNat.add(BNat.add(a, c), k), BNat.add(a, BNat.add(c, k)), BNat.add_assoc(a, c, k))
  e2 = Equal.trans(BNat, BNat.add(BNat.add(a, k), c), BNat.add(a, BNat.add(k, c)), BNat.add(b, c), s1, Equal.trans(BNat, BNat.add(a, BNat.add(k, c)), BNat.add(a, BNat.add(c, k)), BNat.add(b, c), s2, Equal.trans(BNat, BNat.add(a, BNat.add(c, k)), BNat.add(BNat.add(a, c), k), BNat.add(b, c), s3, e)))
  ExIntro{k, BNat.add_cancel_r(c, BNat.add(a, k), b, e2)}

def BNat.le_mul_r(+a: BNat, +b: BNat, +c: BNat, h: BNat.le(a, b)) -> BNat.le(BNat.mul(a, c), BNat.mul(b, c)):
  ExIntro{+k, e} = h
  s1 = Equal.sym(BNat, BNat.mul(BNat.add(a, k), c), BNat.add(BNat.mul(a, c), BNat.mul(k, c)), BNat.mul_add_l(a, k, c))
  s2 = Equal.cong(BNat, BNat, t => BNat.mul(t, c), BNat.add(a, k), b, e)
  ExIntro{BNat.mul(k, c), Equal.trans(BNat, BNat.add(BNat.mul(a, c), BNat.mul(k, c)), BNat.mul(BNat.add(a, k), c), BNat.mul(b, c), s1, s2)}

def BNat.le_mul_l(+a: BNat, +b: BNat, +c: BNat, h: BNat.le(a, b)) -> BNat.le(BNat.mul(c, a), BNat.mul(c, b)):
  BNat.le_rw(BNat.mul(a, c), BNat.mul(c, a), BNat.mul(b, c), BNat.mul(c, b), BNat.mul_comm(a, c), BNat.mul_comm(b, c), BNat.le_mul_r(a, b, c, h))

def BNat.le_of_lt(+a: BNat, +b: BNat, h: BNat.lt(a, b)) -> BNat.le(a, b):
  ExIntro{+k, e} = h
  s1 = BNat.add_succ_r(a, k)
  s2 = Equal.sym(BNat, BNat.add(BNat.succ(a), k), BNat.succ(BNat.add(a, k)), BNat.add_succ_l(a, k))
  ExIntro{BNat.succ(k), Equal.trans(BNat, BNat.add(a, BNat.succ(k)), BNat.succ(BNat.add(a, k)), b, s1, Equal.trans(BNat, BNat.succ(BNat.add(a, k)), BNat.add(BNat.succ(a), k), b, s2, e))}

def BNat.succ_ne_zero(k: BNat, h: {BNat.succ(k) == BZ{} : BNat}) -> Empty:
  match k h:
    case BZ{} h:
      BNat.bz_ne_bp(P1{}, Equal.sym(BNat, BP{P1{}}, BZ{}, h))
    case BP{p} h:
      BNat.bz_ne_bp(Pos.succ(p), Equal.sym(BNat, BP{Pos.succ(p)}, BZ{}, h))

def BNat.lt_irrefl(+a: BNat, h: BNat.lt(a, a)) -> Empty:
  ExIntro{+k, e} = h
  s1 = BNat.add_succ_r(a, k)
  s2 = Equal.sym(BNat, BNat.add(BNat.succ(a), k), BNat.succ(BNat.add(a, k)), BNat.add_succ_l(a, k))
  s3 = Equal.trans(BNat, BNat.add(a, BNat.succ(k)), BNat.succ(BNat.add(a, k)), a, s1, Equal.trans(BNat, BNat.succ(BNat.add(a, k)), BNat.add(BNat.succ(a), k), a, s2, e))
  e2 = Equal.trans(BNat, BNat.add(a, BNat.succ(k)), a, BNat.add(a, BZ{}), s3, Equal.sym(BNat, BNat.add(a, BZ{}), a, BNat.add_zero_r(a)))
  e3 = BNat.add_cancel_l(a, BNat.succ(k), BZ{}, e2)
  BNat.succ_ne_zero(k, e3)

def Pos.lt_to_bnat_lt.zero(+q: Pos) -> BNat.lt(BZ{}, BP{q}):
  match q:
    case P1{}:
      ExIntro{BZ{}, {==}}
    case P0{r}:
      ExIntro{BP{Pos.pred_double(r)}, Equal.cong(Pos, BNat, t => BP{t}, Pos.succ(Pos.pred_double(r)), P0{r}, Pos.succ_pred_double(r))}
    case PI{r}:
      ExIntro{BP{P0{r}}, {==}}

def Pos.lt_to_bnat_lt.go(+p: Pos, +q: Pos, +k: Pos, e: {Pos.add(p, k) == q : Pos}) -> BNat.lt(BP{p}, BP{q}):
  match k e:
    case P1{} e:
      ExIntro{BZ{}, Equal.cong(Pos, BNat, t => BP{t}, Pos.succ(p), q, Equal.trans(Pos, Pos.succ(p), Pos.add(p, P1{}), q, Equal.sym(Pos, Pos.add(p, P1{}), Pos.succ(p), Pos.add_one_r(p)), e))}
    case P0{r} e:
      e1 = Equal.trans(Pos, Pos.add(Pos.succ(p), Pos.pred_double(r)), Pos.succ(Pos.add(p, Pos.pred_double(r))), Pos.add(p, Pos.succ(Pos.pred_double(r))), Pos.add_succ_l(p, Pos.pred_double(r)), Equal.sym(Pos, Pos.add(p, Pos.succ(Pos.pred_double(r))), Pos.succ(Pos.add(p, Pos.pred_double(r))), Pos.add_succ_r(p, Pos.pred_double(r))))
      e2 = Equal.cong(Pos, Pos, t => Pos.add(p, t), Pos.succ(Pos.pred_double(r)), P0{r}, Pos.succ_pred_double(r))
      ExIntro{BP{Pos.pred_double(r)}, Equal.cong(Pos, BNat, t => BP{t}, Pos.add(Pos.succ(p), Pos.pred_double(r)), q, Equal.trans(Pos, Pos.add(Pos.succ(p), Pos.pred_double(r)), Pos.add(p, P0{r}), q, Equal.trans(Pos, Pos.add(Pos.succ(p), Pos.pred_double(r)), Pos.add(p, Pos.succ(Pos.pred_double(r))), Pos.add(p, P0{r}), e1, e2), e))}
    case PI{r} e:
      e1 = Equal.trans(Pos, Pos.add(Pos.succ(p), P0{r}), Pos.succ(Pos.add(p, P0{r})), Pos.add(p, PI{r}), Pos.add_succ_l(p, P0{r}), Equal.sym(Pos, Pos.add(p, Pos.succ(P0{r})), Pos.succ(Pos.add(p, P0{r})), Pos.add_succ_r(p, P0{r})))
      ExIntro{BP{P0{r}}, Equal.cong(Pos, BNat, t => BP{t}, Pos.add(Pos.succ(p), P0{r}), q, Equal.trans(Pos, Pos.add(Pos.succ(p), P0{r}), Pos.add(p, PI{r}), q, e1, e))}

def Pos.lt_to_bnat_lt(+p: Pos, +q: Pos, h: Pos.lt(p, q)) -> BNat.lt(BP{p}, BP{q}):
  ExIntro{+k, e} = h
  Pos.lt_to_bnat_lt.go(p, q, k, e)

def BNat.tri.pos(+p: Pos, +q: Pos, w: Pos.CmpContWitness<EQ{}, p, q>) -> POr<&2, &2, BNat.lt(BP{p}, BP{q}), POr<&2, &2, {BP{p} == BP{q} : BNat}, BNat.lt(BP{q}, BP{p})>>:
  match w:
    case CCLT{h, _}:
      OrL{Pos.lt_to_bnat_lt(p, q, h)}
    case CCEQ{e, _}:
      OrR{OrL{Equal.cong(Pos, BNat, t => BP{t}, p, q, e)}}
    case CCGT{h, _}:
      OrR{OrR{Pos.lt_to_bnat_lt(q, p, h)}}

def BNat.tri(+a: BNat, +b: BNat) -> POr<&2, &2, BNat.lt(a, b), POr<&2, &2, {a == b : BNat}, BNat.lt(b, a)>>:
  match a b:
    case BZ{} BZ{}:
      OrR{OrL{{==}}}
    case BZ{} BP{q}:
      OrL{Pos.lt_to_bnat_lt.zero(q)}
    case BP{p} BZ{}:
      OrR{OrR{Pos.lt_to_bnat_lt.zero(p)}}
    case BP{p} BP{q}:
      BNat.tri.pos(p, q, Pos.cmp_cont_witness(p, q, EQ{}))

def BNat.mul_pos_cancel_le.gt(+a: BNat, +b: BNat, +c: Pos, h: BNat.le(BNat.mul(a, BP{c}), BNat.mul(b, BP{c})), hgt: BNat.lt(b, a), hc: BNat.lt(BZ{}, BP{c})) -> BNat.le(a, b):
  ExIntro{+k, e} = hgt
  ExIntro{+cM1, eC} = hc
  e1 = Equal.trans(BNat, BNat.add(BNat.mul(BNat.succ(b), BP{c}), BNat.mul(k, BP{c})), BNat.mul(BNat.add(BNat.succ(b), k), BP{c}), BNat.mul(a, BP{c}), Equal.sym(BNat, BNat.mul(BNat.add(BNat.succ(b), k), BP{c}), BNat.add(BNat.mul(BNat.succ(b), BP{c}), BNat.mul(k, BP{c})), BNat.mul_add_l(BNat.succ(b), k, BP{c})), Equal.cong(BNat, BNat, x => BNat.mul(x, BP{c}), BNat.add(BNat.succ(b), k), a, e))
  eSB = Equal.trans(BNat, BNat.mul(BNat.succ(b), BP{c}), BNat.mul(BNat.add(b, BP{P1{}}), BP{c}), BNat.add(BNat.mul(b, BP{c}), BP{c}), Equal.cong(BNat, BNat, x => BNat.mul(x, BP{c}), BNat.succ(b), BNat.add(b, BP{P1{}}), Equal.sym(BNat, BNat.add(b, BP{P1{}}), BNat.succ(b), Equal.trans(BNat, BNat.add(b, BNat.succ(BZ{})), BNat.succ(BNat.add(b, BZ{})), BNat.succ(b), BNat.add_succ_r(b, BZ{}), Equal.cong(BNat, BNat, BNat.succ, BNat.add(b, BZ{}), b, BNat.add_zero_r(b))))), Equal.trans(BNat, BNat.mul(BNat.add(b, BP{P1{}}), BP{c}), BNat.add(BNat.mul(b, BP{c}), BNat.mul(BP{P1{}}, BP{c})), BNat.add(BNat.mul(b, BP{c}), BP{c}), BNat.mul_add_l(b, BP{P1{}}, BP{c}), Equal.cong(BNat, BNat, x => BNat.add(BNat.mul(b, BP{c}), x), BNat.mul(BP{P1{}}, BP{c}), BP{c}, BNat.mul_one_l(BP{c}))))
  +bc = BNat.mul(b, BP{c})
  +kc = BNat.mul(k, BP{c})
  sA = BNat.add_succ_l(bc, BNat.add(cM1, kc))
  sB = Equal.sym(BNat, BNat.add(bc, BNat.succ(BNat.add(cM1, kc))), BNat.succ(BNat.add(bc, BNat.add(cM1, kc))), BNat.add_succ_r(bc, BNat.add(cM1, kc)))
  sC = Equal.cong(BNat, BNat, x => BNat.add(bc, x), BNat.succ(BNat.add(cM1, kc)), BNat.add(BNat.succ(cM1), kc), Equal.sym(BNat, BNat.add(BNat.succ(cM1), kc), BNat.succ(BNat.add(cM1, kc)), BNat.add_succ_l(cM1, kc)))
  sD = Equal.cong(BNat, BNat, x => BNat.add(bc, BNat.add(x, kc)), BNat.succ(cM1), BP{c}, Equal.trans(BNat, BNat.succ(cM1), BNat.add(BNat.succ(BZ{}), cM1), BP{c}, Equal.sym(BNat, BNat.add(BNat.succ(BZ{}), cM1), BNat.succ(cM1), BNat.add_succ_l(BZ{}, cM1)), eC))
  sE = Equal.sym(BNat, BNat.add(BNat.add(bc, BP{c}), kc), BNat.add(bc, BNat.add(BP{c}, kc)), BNat.add_assoc(bc, BP{c}, kc))
  sF = Equal.cong(BNat, BNat, x => BNat.add(x, kc), BNat.add(bc, BP{c}), BNat.mul(BNat.succ(b), BP{c}), Equal.sym(BNat, BNat.mul(BNat.succ(b), BP{c}), BNat.add(bc, BP{c}), eSB))
  eLt = Equal.trans(BNat, BNat.add(BNat.succ(bc), BNat.add(cM1, kc)), BNat.succ(BNat.add(bc, BNat.add(cM1, kc))), BNat.mul(a, BP{c}), sA, Equal.trans(BNat, BNat.succ(BNat.add(bc, BNat.add(cM1, kc))), BNat.add(bc, BNat.succ(BNat.add(cM1, kc))), BNat.mul(a, BP{c}), sB, Equal.trans(BNat, BNat.add(bc, BNat.succ(BNat.add(cM1, kc))), BNat.add(bc, BNat.add(BNat.succ(cM1), kc)), BNat.mul(a, BP{c}), sC, Equal.trans(BNat, BNat.add(bc, BNat.add(BNat.succ(cM1), kc)), BNat.add(bc, BNat.add(BP{c}, kc)), BNat.mul(a, BP{c}), sD, Equal.trans(BNat, BNat.add(bc, BNat.add(BP{c}, kc)), BNat.add(BNat.add(bc, BP{c}), kc), BNat.mul(a, BP{c}), sE, Equal.trans(BNat, BNat.add(BNat.add(bc, BP{c}), kc), BNat.add(BNat.mul(BNat.succ(b), BP{c}), kc), BNat.mul(a, BP{c}), sF, e1))))))
  hLt = {ExIntro{BNat.add(cM1, kc), eLt} : BNat.lt(bc, BNat.mul(a, BP{c}))}
  Empty.elim(BNat.le(a, b), BNat.lt_irrefl(bc, BNat.le_trans(BNat.succ(bc), BNat.mul(a, BP{c}), bc, hLt, h)))

def BNat.mul_pos_cancel_le.go(+a: BNat, +b: BNat, +c: Pos, h: BNat.le(BNat.mul(a, BP{c}), BNat.mul(b, BP{c})), t: POr<&2, &2, BNat.lt(a, b), POr<&2, &2, {a == b : BNat}, BNat.lt(b, a)>>) -> BNat.le(a, b):
  match t:
    case OrL{hlt}:
      BNat.le_of_lt(a, b, hlt)
    case OrR{OrL{heq}}:
      BNat.le_of_eq(a, b, heq)
    case OrR{OrR{hgt}}:
      BNat.mul_pos_cancel_le.gt(a, b, c, h, hgt, Pos.lt_to_bnat_lt.zero(c))

def BNat.mul_pos_cancel_le(+a: BNat, +b: BNat, +c: Pos, h: BNat.le(BNat.mul(a, BP{c}), BNat.mul(b, BP{c}))) -> BNat.le(a, b):
  BNat.mul_pos_cancel_le.go(a, b, c, h, BNat.tri(a, b))

def BNat.le_of_dec.pos(+p: Pos, +q: Pos, h: {Cmp.is_le(Pos.cmp(p, q)) == True{} : Bool}, w: Pos.CmpContWitness<EQ{}, p, q>) -> BNat.le(BP{p}, BP{q}):
  match w:
    case CCLT{hlt, _}:
      BNat.le_of_lt(BP{p}, BP{q}, Pos.lt_to_bnat_lt(p, q, hlt))
    case CCEQ{heq, _}:
      BNat.le_of_eq(BP{p}, BP{q}, Equal.cong(Pos, BNat, t => BP{t}, p, q, heq))
    case CCGT{_, hgt}:
      hFalse = Equal.trans(Bool, False{}, Cmp.is_le(Pos.cmp(p, q)), True{}, Equal.cong(Cmp, Bool, Cmp.is_le, GT{}, Pos.cmp(p, q), Equal.sym(Cmp, Pos.cmp(p, q), GT{}, hgt)), h)
      Empty.elim(BNat.le(BP{p}, BP{q}), Bool.false_ne_true(hFalse))

def BNat.le_of_dec(+a: BNat, +b: BNat, h: {BNat.dec_le(a, b) == True{} : Bool}) -> BNat.le(a, b):
  match a b h:
    case BZ{} b _:
      ExIntro{b, {==}}
    case BP{p} BZ{} h:
      Empty.elim(BNat.le(BP{p}, BZ{}), Bool.false_ne_true(h))
    case BP{p} BP{q} h:
      BNat.le_of_dec.pos(p, q, h, Pos.cmp_cont_witness(p, q, EQ{}))

def BNat.lt_of_dec.pos(+p: Pos, +q: Pos, h: {Cmp.is_le(Pos.cmp(q, p)) == False{} : Bool}, w: Pos.CmpContWitness<EQ{}, q, p>) -> BNat.lt(BP{p}, BP{q}):
  match w:
    case CCLT{_, hlt}:
      hTrue = Equal.trans(Bool, True{}, Cmp.is_le(Pos.cmp(q, p)), False{}, Equal.cong(Cmp, Bool, Cmp.is_le, LT{}, Pos.cmp(q, p), Equal.sym(Cmp, Pos.cmp(q, p), LT{}, hlt)), h)
      Empty.elim(BNat.lt(BP{p}, BP{q}), Bool.true_ne_false(hTrue))
    case CCEQ{_, heq}:
      hTrue = Equal.trans(Bool, True{}, Cmp.is_le(Pos.cmp(q, p)), False{}, Equal.cong(Cmp, Bool, Cmp.is_le, EQ{}, Pos.cmp(q, p), Equal.sym(Cmp, Pos.cmp(q, p), EQ{}, heq)), h)
      Empty.elim(BNat.lt(BP{p}, BP{q}), Bool.true_ne_false(hTrue))
    case CCGT{hgt, _}:
      Pos.lt_to_bnat_lt(p, q, hgt)

def BNat.lt_of_dec(+a: BNat, +b: BNat, h: {BNat.dec_le(b, a) == False{} : Bool}) -> BNat.lt(a, b):
  match a b h:
    case a BZ{} h:
      Empty.elim(BNat.lt(a, BZ{}), Bool.true_ne_false(h))
    case BZ{} BP{q} _:
      Pos.lt_to_bnat_lt.zero(q)
    case BP{p} BP{q} h:
      BNat.lt_of_dec.pos(p, q, h, Pos.cmp_cont_witness(q, p, EQ{}))

def BNat.eq_of_is_eq.pos(+p: Pos, +q: Pos, h: {Cmp.is_eq(Pos.cmp(p, q)) == True{} : Bool}, w: Pos.CmpContWitness<EQ{}, p, q>) -> {BP{p} == BP{q} : BNat}:
  match w:
    case CCLT{_, hlt}:
      hFalse = Equal.trans(Bool, False{}, Cmp.is_eq(Pos.cmp(p, q)), True{}, Equal.cong(Cmp, Bool, Cmp.is_eq, LT{}, Pos.cmp(p, q), Equal.sym(Cmp, Pos.cmp(p, q), LT{}, hlt)), h)
      Empty.elim({BP{p} == BP{q} : BNat}, Bool.false_ne_true(hFalse))
    case CCEQ{heq, _}:
      Equal.cong(Pos, BNat, t => BP{t}, p, q, heq)
    case CCGT{_, hgt}:
      hFalse = Equal.trans(Bool, False{}, Cmp.is_eq(Pos.cmp(p, q)), True{}, Equal.cong(Cmp, Bool, Cmp.is_eq, GT{}, Pos.cmp(p, q), Equal.sym(Cmp, Pos.cmp(p, q), GT{}, hgt)), h)
      Empty.elim({BP{p} == BP{q} : BNat}, Bool.false_ne_true(hFalse))

def BNat.eq_of_is_eq(+a: BNat, +b: BNat, h: {BNat.is_eq(a, b) == True{} : Bool}) -> {a == b : BNat}:
  match a b h:
    case BZ{} BZ{} _:
      {==}
    case BZ{} BP{q} h:
      Empty.elim({BZ{} == BP{q} : BNat}, Bool.false_ne_true(h))
    case BP{p} BZ{} h:
      Empty.elim({BP{p} == BZ{} : BNat}, Bool.false_ne_true(h))
    case BP{p} BP{q} h:
      BNat.eq_of_is_eq.pos(p, q, h, Pos.cmp_cont_witness(p, q, EQ{}))


# ----------------------------------------------------------------------------
# 4. Constructive Signed Integers (`Z` = difference pairs `(p, n)`)
# ----------------------------------------------------------------------------

type Z is Data:
  Z{p: BNat, n: BNat}

def Z.p(x: Z) -> BNat:
  Z{p, _} = x
  p

def Z.n(x: Z) -> BNat:
  Z{_, n} = x
  n

def Z.zero() -> Z: Z{BZ{}, BZ{}}
def Z.one() -> Z: Z{BP{P1{}}, BZ{}}
def Z.of_bnat(k: BNat) -> Z: Z{k, BZ{}}
def Z.of_pos(p: Pos) -> Z: Z{BP{p}, BZ{}}

def Z.neg(x: Z) -> Z:
  Z{p, n} = x
  Z{n, p}

def Z.add(x: Z, y: Z) -> Z:
  Z{xp, xn} = x
  Z{yp, yn} = y
  Z{BNat.add(xp, yp), BNat.add(xn, yn)}

def Z.sub(x: Z, y: Z) -> Z:
  Z.add(x, Z.neg(y))

def Z.mul(+x: Z, +y: Z) -> Z:
  Z{xp, xn} = x
  Z{yp, yn} = y
  Z{BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp))}

def Z.mul_pos(+k: Pos, x: Z) -> Z:
  Z{xp, xn} = x
  Z{BNat.mul(xp, BP{k}), BNat.mul(xn, BP{k})}

def Z.eq(+x: Z, +y: Z) -> Data:
  {BNat.add(Z.p(x), Z.n(y)) == BNat.add(Z.p(y), Z.n(x)) : BNat}

def Z.le(+x: Z, +y: Z) -> Data:
  BNat.le(BNat.add(Z.p(x), Z.n(y)), BNat.add(Z.p(y), Z.n(x)))

def Z.lt(+x: Z, +y: Z) -> Data:
  BNat.lt(BNat.add(Z.p(x), Z.n(y)), BNat.add(Z.p(y), Z.n(x)))

def Z.mk_cong(-p1: BNat, -p2: BNat, -n1: BNat, -n2: BNat, hp: {p1 == p2 : BNat}, hn: {n1 == n2 : BNat}) -> {Z{p1, n1} == Z{p2, n2} : Z}:
  %hp : {Z{p1, n1} == Z{_, n2} : Z}
  %hn : {Z{p1, n1} == Z{p1, _} : Z}
  {==}

def Z.eq_rw(-a: Z, -a2: Z, -b: Z, -b2: Z, ha: {a == a2 : Z}, hb: {b == b2 : Z}, h: Z.eq(a, b)) -> Z.eq(a2, b2):
  %ha : Z.eq(_, b2)
  %hb : Z.eq(a, _)
  h

def Z.le_rw(-a: Z, -a2: Z, -b: Z, -b2: Z, ha: {a == a2 : Z}, hb: {b == b2 : Z}, h: Z.le(a, b)) -> Z.le(a2, b2):
  %ha : Z.le(_, b2)
  %hb : Z.le(a, _)
  h

def Z.lt_rw(-a: Z, -a2: Z, -b: Z, -b2: Z, ha: {a == a2 : Z}, hb: {b == b2 : Z}, h: Z.lt(a, b)) -> Z.lt(a2, b2):
  %ha : Z.lt(_, b2)
  %hb : Z.lt(a, _)
  h

def Z.eq_refl(+x: Z) -> Z.eq(x, x):
  {==}

def Z.eq_sym(+x: Z, +y: Z, h: Z.eq(x, y)) -> Z.eq(y, x):
  Equal.sym(BNat, BNat.add(Z.p(x), Z.n(y)), BNat.add(Z.p(y), Z.n(x)), h)

def Z.le_refl(+x: Z) -> Z.le(x, x):
  BNat.le_refl(BNat.add(Z.p(x), Z.n(x)))

def Z.le_of_eq(+a: Z, +b: Z, h: Z.eq(a, b)) -> Z.le(a, b):
  BNat.le_of_eq(BNat.add(Z.p(a), Z.n(b)), BNat.add(Z.p(b), Z.n(a)), h)

def Z.le_antisymm(+a: Z, +b: Z, h1: Z.le(a, b), h2: Z.le(b, a)) -> Z.eq(a, b):
  BNat.le_antisymm(BNat.add(Z.p(a), Z.n(b)), BNat.add(Z.p(b), Z.n(a)), h1, h2)

def Z.le_trans(+x: Z, +y: Z, +z: Z, h1: Z.le(x, y), h2: Z.le(y, z)) -> Z.le(x, z):
  +xp = Z.p(x)
  +xn = Z.n(x)
  +yp = Z.p(y)
  +yn = Z.n(y)
  +zp = Z.p(z)
  +zn = Z.n(z)
  lhs = Equal.trans(BNat,
    BNat.add(BNat.add(xp, zn), BNat.add(yp, yn)),
    BNat.add(BNat.add(xp, yn), BNat.add(yp, zn)),
    BNat.add(BNat.add(xp, yn), BNat.add(yp, zn)),
    Equal.trans(BNat,
      BNat.add(BNat.add(xp, zn), BNat.add(yp, yn)),
      BNat.add(BNat.add(xp, yn), BNat.add(zn, yp)),
      BNat.add(BNat.add(xp, yn), BNat.add(yp, zn)),
      Equal.trans(BNat,
        BNat.add(BNat.add(xp, zn), BNat.add(yp, yn)),
        BNat.add(BNat.add(xp, zn), BNat.add(yn, yp)),
        BNat.add(BNat.add(xp, yn), BNat.add(zn, yp)),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.add(xp, zn), t), BNat.add(yp, yn), BNat.add(yn, yp), BNat.add_comm(yp, yn)),
        BNat.add4(xp, zn, yn, yp)),
      Equal.cong(BNat, BNat, t => BNat.add(BNat.add(xp, yn), t), BNat.add(zn, yp), BNat.add(yp, zn), BNat.add_comm(zn, yp))),
    {==})
  rhs = Equal.trans(BNat,
    BNat.add(BNat.add(yp, xn), BNat.add(zp, yn)),
    BNat.add(BNat.add(zp, xn), BNat.add(yp, yn)),
    BNat.add(BNat.add(zp, xn), BNat.add(yp, yn)),
    Equal.trans(BNat,
      BNat.add(BNat.add(yp, xn), BNat.add(zp, yn)),
      BNat.add(BNat.add(yp, zp), BNat.add(xn, yn)),
      BNat.add(BNat.add(zp, xn), BNat.add(yp, yn)),
      BNat.add4(yp, xn, zp, yn),
      Equal.trans(BNat,
        BNat.add(BNat.add(yp, zp), BNat.add(xn, yn)),
        BNat.add(BNat.add(zp, yp), BNat.add(xn, yn)),
        BNat.add(BNat.add(zp, xn), BNat.add(yp, yn)),
        Equal.cong(BNat, BNat, t => BNat.add(t, BNat.add(xn, yn)), BNat.add(yp, zp), BNat.add(zp, yp), BNat.add_comm(yp, zp)),
        BNat.add4(zp, yp, xn, yn))),
    {==})
  mid = BNat.le_trans(
    BNat.add(BNat.add(xp, yn), BNat.add(yp, zn)),
    BNat.add(BNat.add(yp, xn), BNat.add(yp, zn)),
    BNat.add(BNat.add(yp, xn), BNat.add(zp, yn)),
    BNat.le_add_r(BNat.add(xp, yn), BNat.add(yp, xn), BNat.add(yp, zn), h1),
    BNat.le_add_l(BNat.add(yp, zn), BNat.add(zp, yn), BNat.add(yp, xn), h2))
  BNat.le_add_cancel_r(BNat.add(xp, zn), BNat.add(zp, xn), BNat.add(yp, yn),
    BNat.le_rw(
      BNat.add(BNat.add(xp, yn), BNat.add(yp, zn)),
      BNat.add(BNat.add(xp, zn), BNat.add(yp, yn)),
      BNat.add(BNat.add(yp, xn), BNat.add(zp, yn)),
      BNat.add(BNat.add(zp, xn), BNat.add(yp, yn)),
      Equal.sym(BNat, BNat.add(BNat.add(xp, zn), BNat.add(yp, yn)), BNat.add(BNat.add(xp, yn), BNat.add(yp, zn)), lhs),
      rhs, mid))

def Z.le_add_le(+a: Z, +b: Z, +c: Z, +d: Z, h1: Z.le(a, b), h2: Z.le(c, d)) -> Z.le(Z.add(a, c), Z.add(b, d)):
  match a b c d h1 h2:
    case Z{ap, an} Z{bp, bn} Z{cp, cn} Z{dp, dn} h1 h2:
      mid = BNat.le_trans(
        BNat.add(BNat.add(ap, bn), BNat.add(cp, dn)),
        BNat.add(BNat.add(bp, an), BNat.add(cp, dn)),
        BNat.add(BNat.add(bp, an), BNat.add(dp, cn)),
        BNat.le_add_r(BNat.add(ap, bn), BNat.add(bp, an), BNat.add(cp, dn), h1),
        BNat.le_add_l(BNat.add(cp, dn), BNat.add(dp, cn), BNat.add(bp, an), h2))
      BNat.le_rw(
        BNat.add(BNat.add(ap, bn), BNat.add(cp, dn)),
        BNat.add(BNat.add(ap, cp), BNat.add(bn, dn)),
        BNat.add(BNat.add(bp, an), BNat.add(dp, cn)),
        BNat.add(BNat.add(bp, dp), BNat.add(an, cn)),
        BNat.add4(ap, bn, cp, dn),
        BNat.add4(bp, an, dp, cn),
        mid)

def Z.le_add_cancel_left(+a: Z, +b: Z, +c: Z, h: Z.le(Z.add(c, a), Z.add(c, b))) -> Z.le(a, b):
  match a b c h:
    case Z{ap, an} Z{bp, bn} Z{cp, cn} h:
      eL = Equal.trans(BNat,
        BNat.add(BNat.add(cp, ap), BNat.add(cn, bn)),
        BNat.add(BNat.add(cp, cn), BNat.add(ap, bn)),
        BNat.add(BNat.add(ap, bn), BNat.add(cp, cn)),
        BNat.add4(cp, ap, cn, bn),
        BNat.add_comm(BNat.add(cp, cn), BNat.add(ap, bn)))
      eR = Equal.trans(BNat,
        BNat.add(BNat.add(cp, bp), BNat.add(cn, an)),
        BNat.add(BNat.add(cp, cn), BNat.add(bp, an)),
        BNat.add(BNat.add(bp, an), BNat.add(cp, cn)),
        BNat.add4(cp, bp, cn, an),
        BNat.add_comm(BNat.add(cp, cn), BNat.add(bp, an)))
      h1 = BNat.le_rw(
        BNat.add(BNat.add(cp, ap), BNat.add(cn, bn)),
        BNat.add(BNat.add(ap, bn), BNat.add(cp, cn)),
        BNat.add(BNat.add(cp, bp), BNat.add(cn, an)),
        BNat.add(BNat.add(bp, an), BNat.add(cp, cn)),
        eL, eR, h)
      BNat.le_add_cancel_r(BNat.add(ap, bn), BNat.add(bp, an), BNat.add(cp, cn), h1)

def Z.le_mul_pos(+k: Pos, +x: Z, +y: Z, h: Z.le(x, y)) -> Z.le(Z.mul_pos(k, x), Z.mul_pos(k, y)):
  match x y h:
    case Z{xp, xn} Z{yp, yn} h:
      BNat.le_rw(
        BNat.mul(BNat.add(xp, yn), BP{k}),
        BNat.add(BNat.mul(xp, BP{k}), BNat.mul(yn, BP{k})),
        BNat.mul(BNat.add(yp, xn), BP{k}),
        BNat.add(BNat.mul(yp, BP{k}), BNat.mul(xn, BP{k})),
        BNat.mul_add_l(xp, yn, BP{k}),
        BNat.mul_add_l(yp, xn, BP{k}),
        BNat.le_mul_r(BNat.add(xp, yn), BNat.add(yp, xn), BP{k}, h))

def Z.le_mul_pos_cancel(+k: Pos, +x: Z, +y: Z, h: Z.le(Z.mul_pos(k, x), Z.mul_pos(k, y))) -> Z.le(x, y):
  match x y h:
    case Z{xp, xn} Z{yp, yn} h:
      h1 = BNat.le_rw(
        BNat.add(BNat.mul(xp, BP{k}), BNat.mul(yn, BP{k})),
        BNat.mul(BNat.add(xp, yn), BP{k}),
        BNat.add(BNat.mul(yp, BP{k}), BNat.mul(xn, BP{k})),
        BNat.mul(BNat.add(yp, xn), BP{k}),
        Equal.sym(BNat, BNat.mul(BNat.add(xp, yn), BP{k}), BNat.add(BNat.mul(xp, BP{k}), BNat.mul(yn, BP{k})), BNat.mul_add_l(xp, yn, BP{k})),
        Equal.sym(BNat, BNat.mul(BNat.add(yp, xn), BP{k}), BNat.add(BNat.mul(yp, BP{k}), BNat.mul(xn, BP{k})), BNat.mul_add_l(yp, xn, BP{k})),
        h)
      BNat.mul_pos_cancel_le(BNat.add(xp, yn), BNat.add(yp, xn), k, h1)

def Z.eq_mul_pos(+k: Pos, +x: Z, +y: Z, h: Z.eq(x, y)) -> Z.eq(Z.mul_pos(k, x), Z.mul_pos(k, y)):
  match x y h:
    case Z{xp, xn} Z{yp, yn} h:
      s1 = Equal.sym(BNat, BNat.mul(BNat.add(xp, yn), BP{k}), BNat.add(BNat.mul(xp, BP{k}), BNat.mul(yn, BP{k})), BNat.mul_add_l(xp, yn, BP{k}))
      s2 = Equal.cong(BNat, BNat, t => BNat.mul(t, BP{k}), BNat.add(xp, yn), BNat.add(yp, xn), h)
      s3 = BNat.mul_add_l(yp, xn, BP{k})
      Equal.trans(BNat, BNat.add(BNat.mul(xp, BP{k}), BNat.mul(yn, BP{k})), BNat.mul(BNat.add(xp, yn), BP{k}), BNat.add(BNat.mul(yp, BP{k}), BNat.mul(xn, BP{k})), s1, Equal.trans(BNat, BNat.mul(BNat.add(xp, yn), BP{k}), BNat.mul(BNat.add(yp, xn), BP{k}), BNat.add(BNat.mul(yp, BP{k}), BNat.mul(xn, BP{k})), s2, s3))

law Z.mul_pos_assoc:
  for +k: Pos
  for +m: Pos
  for +x: Z
  {Z.mul_pos(m, Z.mul_pos(k, x)) == Z.mul_pos(Pos.mul(k, m), x) : Z}

def Z.mul_pos_assoc(k, m, x):
  match x:
    case Z{p, n}:
      Z.mk_cong(
        BNat.mul(BNat.mul(p, BP{k}), BP{m}), BNat.mul(p, BP{Pos.mul(k, m)}),
        BNat.mul(BNat.mul(n, BP{k}), BP{m}), BNat.mul(n, BP{Pos.mul(k, m)}),
        BNat.mul_assoc(p, BP{k}, BP{m}),
        BNat.mul_assoc(n, BP{k}, BP{m}))

law Z.mul_pos_comm:
  for +k: Pos
  for +m: Pos
  for +x: Z
  {Z.mul_pos(m, Z.mul_pos(k, x)) == Z.mul_pos(k, Z.mul_pos(m, x)) : Z}

def Z.mul_pos_comm(k, m, x):
  s1 = Z.mul_pos_assoc(k, m, x)
  s2 = Equal.cong(Pos, Z, t => Z.mul_pos(t, x), Pos.mul(k, m), Pos.mul(m, k), Pos.mul_comm(k, m))
  s3 = Equal.sym(Z, Z.mul_pos(k, Z.mul_pos(m, x)), Z.mul_pos(Pos.mul(m, k), x), Z.mul_pos_assoc(m, k, x))
  Equal.trans(Z, Z.mul_pos(m, Z.mul_pos(k, x)), Z.mul_pos(Pos.mul(k, m), x), Z.mul_pos(k, Z.mul_pos(m, x)), s1, Equal.trans(Z, Z.mul_pos(Pos.mul(k, m), x), Z.mul_pos(Pos.mul(m, k), x), Z.mul_pos(k, Z.mul_pos(m, x)), s2, s3))

law Z.mul_pos_add:
  for +k: Pos
  for +x: Z
  for +y: Z
  {Z.mul_pos(k, Z.add(x, y)) == Z.add(Z.mul_pos(k, x), Z.mul_pos(k, y)) : Z}

def Z.mul_pos_add(k, x, y):
  match x y:
    case Z{xp, xn} Z{yp, yn}:
      Z.mk_cong(
        BNat.mul(BNat.add(xp, yp), BP{k}), BNat.add(BNat.mul(xp, BP{k}), BNat.mul(yp, BP{k})),
        BNat.mul(BNat.add(xn, yn), BP{k}), BNat.add(BNat.mul(xn, BP{k}), BNat.mul(yn, BP{k})),
        BNat.mul_add_l(xp, yp, BP{k}),
        BNat.mul_add_l(xn, yn, BP{k}))

def Z.mul_comm(+x: Z, +y: Z) -> Z.eq(Z.mul(x, y), Z.mul(y, x)):
  match x y:
    case Z{xp, xn} Z{yp, yn}:
      h1 = Equal.trans(BNat,
        BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)),
        BNat.add(BNat.mul(yp, xp), BNat.mul(xn, yn)),
        BNat.add(BNat.mul(yp, xp), BNat.mul(yn, xn)),
        Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(xn, yn)), BNat.mul(xp, yp), BNat.mul(yp, xp), BNat.mul_comm(xp, yp)),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(yp, xp), t), BNat.mul(xn, yn), BNat.mul(yn, xn), BNat.mul_comm(xn, yn)))
      h2 = Equal.trans(BNat,
        BNat.add(BNat.mul(yp, xn), BNat.mul(yn, xp)),
        BNat.add(BNat.mul(yn, xp), BNat.mul(yp, xn)),
        BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)),
        BNat.add_comm(BNat.mul(yp, xn), BNat.mul(yn, xp)),
        Equal.trans(BNat,
          BNat.add(BNat.mul(yn, xp), BNat.mul(yp, xn)),
          BNat.add(BNat.mul(xp, yn), BNat.mul(yp, xn)),
          BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)),
          Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(yp, xn)), BNat.mul(yn, xp), BNat.mul(xp, yn), BNat.mul_comm(yn, xp)),
          Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(xp, yn), t), BNat.mul(yp, xn), BNat.mul(xn, yp), BNat.mul_comm(yp, xn))))
      Equal.trans(BNat,
        BNat.add(BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), BNat.add(BNat.mul(yp, xn), BNat.mul(yn, xp))),
        BNat.add(BNat.add(BNat.mul(yp, xp), BNat.mul(yn, xn)), BNat.add(BNat.mul(yp, xn), BNat.mul(yn, xp))),
        BNat.add(BNat.add(BNat.mul(yp, xp), BNat.mul(yn, xn)), BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp))),
        Equal.cong(BNat, BNat, t => BNat.add(t, BNat.add(BNat.mul(yp, xn), BNat.mul(yn, xp))), BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), BNat.add(BNat.mul(yp, xp), BNat.mul(yn, xn)), h1),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.add(BNat.mul(yp, xp), BNat.mul(yn, xn)), t), BNat.add(BNat.mul(yp, xn), BNat.mul(yn, xp)), BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)), h2))

def Z.le_mul_nonneg(+a: Z, +b: Z, +c: Z, hab: Z.le(a, b), hc: Z.le(Z.zero(), c)) -> Z.le(Z.mul(a, c), Z.mul(b, c)):
  match a b c hab hc:
    case Z{ap, an} Z{bp, bn} Z{cp, cn} hab hc:
      ExIntro{+k, ek} = hab
      ExIntro{+d, ed} = hc
      +ecp = Equal.trans(BNat, BNat.add(cn, d), cp, cp, Equal.trans(BNat, BNat.add(cn, d), BNat.add(cp, BZ{}), cp, ed, BNat.add_zero_r(cp)), {==})
      +X = BNat.add(ap, bn)
      +Y = BNat.add(bp, an)
      hL = Equal.trans(BNat,
        BNat.add(BNat.add(BNat.mul(ap, cp), BNat.mul(an, cn)), BNat.add(BNat.mul(bp, cn), BNat.mul(bn, cp))),
        BNat.add(BNat.add(BNat.mul(ap, cp), BNat.mul(an, cn)), BNat.add(BNat.mul(bn, cp), BNat.mul(bp, cn))),
        BNat.add(BNat.mul(X, cp), BNat.mul(Y, cn)),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.add(BNat.mul(ap, cp), BNat.mul(an, cn)), t), BNat.add(BNat.mul(bp, cn), BNat.mul(bn, cp)), BNat.add(BNat.mul(bn, cp), BNat.mul(bp, cn)), BNat.add_comm(BNat.mul(bp, cn), BNat.mul(bn, cp))),
        Equal.trans(BNat,
          BNat.add(BNat.add(BNat.mul(ap, cp), BNat.mul(an, cn)), BNat.add(BNat.mul(bn, cp), BNat.mul(bp, cn))),
          BNat.add(BNat.add(BNat.mul(ap, cp), BNat.mul(bn, cp)), BNat.add(BNat.mul(an, cn), BNat.mul(bp, cn))),
          BNat.add(BNat.mul(X, cp), BNat.mul(Y, cn)),
          BNat.add4(BNat.mul(ap, cp), BNat.mul(an, cn), BNat.mul(bn, cp), BNat.mul(bp, cn)),
          Equal.trans(BNat,
            BNat.add(BNat.add(BNat.mul(ap, cp), BNat.mul(bn, cp)), BNat.add(BNat.mul(an, cn), BNat.mul(bp, cn))),
            BNat.add(BNat.mul(X, cp), BNat.add(BNat.mul(an, cn), BNat.mul(bp, cn))),
            BNat.add(BNat.mul(X, cp), BNat.mul(Y, cn)),
            Equal.cong(BNat, BNat, t => BNat.add(t, BNat.add(BNat.mul(an, cn), BNat.mul(bp, cn))), BNat.add(BNat.mul(ap, cp), BNat.mul(bn, cp)), BNat.mul(X, cp), Equal.sym(BNat, BNat.mul(X, cp), BNat.add(BNat.mul(ap, cp), BNat.mul(bn, cp)), BNat.mul_add_l(ap, bn, cp))),
            Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(X, cp), t), BNat.add(BNat.mul(an, cn), BNat.mul(bp, cn)), BNat.mul(Y, cn), Equal.trans(BNat, BNat.add(BNat.mul(an, cn), BNat.mul(bp, cn)), BNat.add(BNat.mul(bp, cn), BNat.mul(an, cn)), BNat.mul(Y, cn), BNat.add_comm(BNat.mul(an, cn), BNat.mul(bp, cn)), Equal.sym(BNat, BNat.mul(Y, cn), BNat.add(BNat.mul(bp, cn), BNat.mul(an, cn)), BNat.mul_add_l(bp, an, cn)))))))
      hR = Equal.trans(BNat,
        BNat.add(BNat.add(BNat.mul(bp, cp), BNat.mul(bn, cn)), BNat.add(BNat.mul(ap, cn), BNat.mul(an, cp))),
        BNat.add(BNat.add(BNat.mul(bp, cp), BNat.mul(bn, cn)), BNat.add(BNat.mul(an, cp), BNat.mul(ap, cn))),
        BNat.add(BNat.mul(Y, cp), BNat.mul(X, cn)),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.add(BNat.mul(bp, cp), BNat.mul(bn, cn)), t), BNat.add(BNat.mul(ap, cn), BNat.mul(an, cp)), BNat.add(BNat.mul(an, cp), BNat.mul(ap, cn)), BNat.add_comm(BNat.mul(ap, cn), BNat.mul(an, cp))),
        Equal.trans(BNat,
          BNat.add(BNat.add(BNat.mul(bp, cp), BNat.mul(bn, cn)), BNat.add(BNat.mul(an, cp), BNat.mul(ap, cn))),
          BNat.add(BNat.add(BNat.mul(bp, cp), BNat.mul(an, cp)), BNat.add(BNat.mul(bn, cn), BNat.mul(ap, cn))),
          BNat.add(BNat.mul(Y, cp), BNat.mul(X, cn)),
          BNat.add4(BNat.mul(bp, cp), BNat.mul(bn, cn), BNat.mul(an, cp), BNat.mul(ap, cn)),
          Equal.trans(BNat,
            BNat.add(BNat.add(BNat.mul(bp, cp), BNat.mul(an, cp)), BNat.add(BNat.mul(bn, cn), BNat.mul(ap, cn))),
            BNat.add(BNat.mul(Y, cp), BNat.add(BNat.mul(bn, cn), BNat.mul(ap, cn))),
            BNat.add(BNat.mul(Y, cp), BNat.mul(X, cn)),
            Equal.cong(BNat, BNat, t => BNat.add(t, BNat.add(BNat.mul(bn, cn), BNat.mul(ap, cn))), BNat.add(BNat.mul(bp, cp), BNat.mul(an, cp)), BNat.mul(Y, cp), Equal.sym(BNat, BNat.mul(Y, cp), BNat.add(BNat.mul(bp, cp), BNat.mul(an, cp)), BNat.mul_add_l(bp, an, cp))),
            Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(Y, cp), t), BNat.add(BNat.mul(bn, cn), BNat.mul(ap, cn)), BNat.mul(X, cn), Equal.trans(BNat, BNat.add(BNat.mul(bn, cn), BNat.mul(ap, cn)), BNat.add(BNat.mul(ap, cn), BNat.mul(bn, cn)), BNat.mul(X, cn), BNat.add_comm(BNat.mul(bn, cn), BNat.mul(ap, cn)), Equal.sym(BNat, BNat.mul(X, cn), BNat.add(BNat.mul(ap, cn), BNat.mul(bn, cn)), BNat.mul_add_l(ap, bn, cn)))))))
      hL2 = Equal.trans(BNat,
        BNat.add(BNat.mul(X, cp), BNat.mul(Y, cn)),
        BNat.add(BNat.mul(X, BNat.add(cn, d)), BNat.mul(Y, cn)),
        BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(X, d)),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(X, t), BNat.mul(Y, cn)), cp, BNat.add(cn, d), Equal.sym(BNat, BNat.add(cn, d), cp, ecp)),
        Equal.trans(BNat,
          BNat.add(BNat.mul(X, BNat.add(cn, d)), BNat.mul(Y, cn)),
          BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(X, d)), BNat.mul(Y, cn)),
          BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(X, d)),
          Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(Y, cn)), BNat.mul(X, BNat.add(cn, d)), BNat.add(BNat.mul(X, cn), BNat.mul(X, d)), BNat.mul_add_r(X, cn, d)),
          Equal.trans(BNat,
            BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(X, d)), BNat.mul(Y, cn)),
            BNat.add(BNat.mul(X, cn), BNat.add(BNat.mul(X, d), BNat.mul(Y, cn))),
            BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(X, d)),
            BNat.add_assoc(BNat.mul(X, cn), BNat.mul(X, d), BNat.mul(Y, cn)),
            Equal.trans(BNat,
              BNat.add(BNat.mul(X, cn), BNat.add(BNat.mul(X, d), BNat.mul(Y, cn))),
              BNat.add(BNat.mul(X, cn), BNat.add(BNat.mul(Y, cn), BNat.mul(X, d))),
              BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(X, d)),
              Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(X, cn), t), BNat.add(BNat.mul(X, d), BNat.mul(Y, cn)), BNat.add(BNat.mul(Y, cn), BNat.mul(X, d)), BNat.add_comm(BNat.mul(X, d), BNat.mul(Y, cn))),
              Equal.sym(BNat, BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(X, d)), BNat.add(BNat.mul(X, cn), BNat.add(BNat.mul(Y, cn), BNat.mul(X, d))), BNat.add_assoc(BNat.mul(X, cn), BNat.mul(Y, cn), BNat.mul(X, d)))))))
      hR2 = Equal.trans(BNat,
        BNat.add(BNat.mul(Y, cp), BNat.mul(X, cn)),
        BNat.add(BNat.mul(Y, BNat.add(cn, d)), BNat.mul(X, cn)),
        BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(Y, d)),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(Y, t), BNat.mul(X, cn)), cp, BNat.add(cn, d), Equal.sym(BNat, BNat.add(cn, d), cp, ecp)),
        Equal.trans(BNat,
          BNat.add(BNat.mul(Y, BNat.add(cn, d)), BNat.mul(X, cn)),
          BNat.add(BNat.add(BNat.mul(Y, cn), BNat.mul(Y, d)), BNat.mul(X, cn)),
          BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(Y, d)),
          Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(X, cn)), BNat.mul(Y, BNat.add(cn, d)), BNat.add(BNat.mul(Y, cn), BNat.mul(Y, d)), BNat.mul_add_r(Y, cn, d)),
          Equal.trans(BNat,
            BNat.add(BNat.add(BNat.mul(Y, cn), BNat.mul(Y, d)), BNat.mul(X, cn)),
            BNat.add(BNat.mul(Y, cn), BNat.add(BNat.mul(Y, d), BNat.mul(X, cn))),
            BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(Y, d)),
            BNat.add_assoc(BNat.mul(Y, cn), BNat.mul(Y, d), BNat.mul(X, cn)),
            Equal.trans(BNat,
              BNat.add(BNat.mul(Y, cn), BNat.add(BNat.mul(Y, d), BNat.mul(X, cn))),
              BNat.add(BNat.mul(Y, cn), BNat.add(BNat.mul(X, cn), BNat.mul(Y, d))),
              BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(Y, d)),
              Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(Y, cn), t), BNat.add(BNat.mul(Y, d), BNat.mul(X, cn)), BNat.add(BNat.mul(X, cn), BNat.mul(Y, d)), BNat.add_comm(BNat.mul(Y, d), BNat.mul(X, cn))),
              Equal.trans(BNat,
                BNat.add(BNat.mul(Y, cn), BNat.add(BNat.mul(X, cn), BNat.mul(Y, d))),
                BNat.add(BNat.add(BNat.mul(Y, cn), BNat.mul(X, cn)), BNat.mul(Y, d)),
                BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(Y, d)),
                Equal.sym(BNat, BNat.add(BNat.add(BNat.mul(Y, cn), BNat.mul(X, cn)), BNat.mul(Y, d)), BNat.add(BNat.mul(Y, cn), BNat.add(BNat.mul(X, cn), BNat.mul(Y, d))), BNat.add_assoc(BNat.mul(Y, cn), BNat.mul(X, cn), BNat.mul(Y, d))),
                Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(Y, d)), BNat.add(BNat.mul(Y, cn), BNat.mul(X, cn)), BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.add_comm(BNat.mul(Y, cn), BNat.mul(X, cn))))))))
      hStep = BNat.le_add_l(BNat.mul(X, d), BNat.mul(Y, d), BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)),
        ExIntro{BNat.mul(k, d), Equal.trans(BNat, BNat.add(BNat.mul(X, d), BNat.mul(k, d)), BNat.mul(BNat.add(X, k), d), BNat.mul(Y, d), Equal.sym(BNat, BNat.mul(BNat.add(X, k), d), BNat.add(BNat.mul(X, d), BNat.mul(k, d)), BNat.mul_add_l(X, k, d)), Equal.cong(BNat, BNat, t => BNat.mul(t, d), BNat.add(X, k), Y, ek))})
      BNat.le_rw(
        BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(X, d)),
        BNat.add(BNat.add(BNat.mul(ap, cp), BNat.mul(an, cn)), BNat.add(BNat.mul(bp, cn), BNat.mul(bn, cp))),
        BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(Y, d)),
        BNat.add(BNat.add(BNat.mul(bp, cp), BNat.mul(bn, cn)), BNat.add(BNat.mul(ap, cn), BNat.mul(an, cp))),
        Equal.sym(BNat, BNat.add(BNat.add(BNat.mul(ap, cp), BNat.mul(an, cn)), BNat.add(BNat.mul(bp, cn), BNat.mul(bn, cp))), BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(X, d)), Equal.trans(BNat, BNat.add(BNat.add(BNat.mul(ap, cp), BNat.mul(an, cn)), BNat.add(BNat.mul(bp, cn), BNat.mul(bn, cp))), BNat.add(BNat.mul(X, cp), BNat.mul(Y, cn)), BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(X, d)), hL, hL2)),
        Equal.sym(BNat, BNat.add(BNat.add(BNat.mul(bp, cp), BNat.mul(bn, cn)), BNat.add(BNat.mul(ap, cn), BNat.mul(an, cp))), BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(Y, d)), Equal.trans(BNat, BNat.add(BNat.add(BNat.mul(bp, cp), BNat.mul(bn, cn)), BNat.add(BNat.mul(ap, cn), BNat.mul(an, cp))), BNat.add(BNat.mul(Y, cp), BNat.mul(X, cn)), BNat.add(BNat.add(BNat.mul(X, cn), BNat.mul(Y, cn)), BNat.mul(Y, d)), hR, hR2)),
        hStep)

def Z.tri(+x: Z, +y: Z) -> POr<&2, &2, Z.lt(x, y), POr<&2, &2, Z.eq(x, y), Z.lt(y, x)>>:
  BNat.tri(BNat.add(Z.p(x), Z.n(y)), BNat.add(Z.p(y), Z.n(x)))

# Extra algebraic helpers on `Z` for clean `Q` proofs

def Z.mul_pos_mul.aux(+p1: BNat, +p2: BNat, +q1: BNat, +q2: BNat, +k: Pos) -> {BNat.mul(BNat.add(BNat.mul(p1, q1), BNat.mul(p2, q2)), BP{k}) == BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), BNat.mul(BNat.mul(p2, BP{k}), q2)) : BNat}:
  %Equal.sym(BNat, BNat.mul(BNat.add(BNat.mul(p1, q1), BNat.mul(p2, q2)), BP{k}), BNat.add(BNat.mul(BNat.mul(p1, q1), BP{k}), BNat.mul(BNat.mul(p2, q2), BP{k})), BNat.mul_add_l(BNat.mul(p1, q1), BNat.mul(p2, q2), BP{k})) : {_ == BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), BNat.mul(BNat.mul(p2, BP{k}), q2)) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.mul(p1, q1), BP{k}), BNat.mul(p1, BNat.mul(q1, BP{k})), BNat.mul_assoc(p1, q1, BP{k})) : {BNat.add(_, BNat.mul(BNat.mul(p2, q2), BP{k})) == BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), BNat.mul(BNat.mul(p2, BP{k}), q2)) : BNat}
  %Equal.sym(BNat, BNat.mul(q1, BP{k}), BNat.mul(BP{k}, q1), BNat.mul_comm(q1, BP{k})) : {BNat.add(BNat.mul(p1, _), BNat.mul(BNat.mul(p2, q2), BP{k})) == BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), BNat.mul(BNat.mul(p2, BP{k}), q2)) : BNat}
  %BNat.mul_assoc(p1, BP{k}, q1) : {BNat.add(_, BNat.mul(BNat.mul(p2, q2), BP{k})) == BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), BNat.mul(BNat.mul(p2, BP{k}), q2)) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.mul(p2, q2), BP{k}), BNat.mul(p2, BNat.mul(q2, BP{k})), BNat.mul_assoc(p2, q2, BP{k})) : {BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), _) == BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), BNat.mul(BNat.mul(p2, BP{k}), q2)) : BNat}
  %Equal.sym(BNat, BNat.mul(q2, BP{k}), BNat.mul(BP{k}, q2), BNat.mul_comm(q2, BP{k})) : {BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), BNat.mul(p2, _)) == BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), BNat.mul(BNat.mul(p2, BP{k}), q2)) : BNat}
  %BNat.mul_assoc(p2, BP{k}, q2) : {BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), _) == BNat.add(BNat.mul(BNat.mul(p1, BP{k}), q1), BNat.mul(BNat.mul(p2, BP{k}), q2)) : BNat}
  {==}

law Z.mul_pos_mul:
  for +k: Pos
  for +x: Z
  for +y: Z
  {Z.mul_pos(k, Z.mul(x, y)) == Z.mul(Z.mul_pos(k, x), y) : Z}

def Z.mul_pos_mul(k, x, y):
  match x y:
    case Z{xp, xn} Z{yp, yn}:
      Z.mk_cong(
        BNat.mul(BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), BP{k}),
        BNat.add(BNat.mul(BNat.mul(xp, BP{k}), yp), BNat.mul(BNat.mul(xn, BP{k}), yn)),
        BNat.mul(BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)), BP{k}),
        BNat.add(BNat.mul(BNat.mul(xp, BP{k}), yn), BNat.mul(BNat.mul(xn, BP{k}), yp)),
        Z.mul_pos_mul.aux(xp, xn, yp, yn, k),
        Z.mul_pos_mul.aux(xp, xn, yn, yp, k))

def Z.mul_mul_pos.aux(+p1: BNat, +p2: BNat, +q1: BNat, +q2: BNat, +k: Pos) -> {BNat.add(BNat.mul(p1, BNat.mul(q1, BP{k})), BNat.mul(p2, BNat.mul(q2, BP{k}))) == BNat.mul(BNat.add(BNat.mul(p1, q1), BNat.mul(p2, q2)), BP{k}) : BNat}:
  %BNat.mul_assoc(p1, q1, BP{k}) : {BNat.add(_, BNat.mul(p2, BNat.mul(q2, BP{k}))) == BNat.mul(BNat.add(BNat.mul(p1, q1), BNat.mul(p2, q2)), BP{k}) : BNat}
  %BNat.mul_assoc(p2, q2, BP{k}) : {BNat.add(BNat.mul(BNat.mul(p1, q1), BP{k}), _) == BNat.mul(BNat.add(BNat.mul(p1, q1), BNat.mul(p2, q2)), BP{k}) : BNat}
  %BNat.mul_add_l(BNat.mul(p1, q1), BNat.mul(p2, q2), BP{k}) : {_ == BNat.mul(BNat.add(BNat.mul(p1, q1), BNat.mul(p2, q2)), BP{k}) : BNat}
  {==}

law Z.mul_mul_pos:
  for +k: Pos
  for +x: Z
  for +y: Z
  {Z.mul(x, Z.mul_pos(k, y)) == Z.mul_pos(k, Z.mul(x, y)) : Z}

def Z.mul_mul_pos(k, x, y):
  match x y:
    case Z{xp, xn} Z{yp, yn}:
      Z.mk_cong(
        BNat.add(BNat.mul(xp, BNat.mul(yp, BP{k})), BNat.mul(xn, BNat.mul(yn, BP{k}))),
        BNat.mul(BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), BP{k}),
        BNat.add(BNat.mul(xp, BNat.mul(yn, BP{k})), BNat.mul(xn, BNat.mul(yp, BP{k}))),
        BNat.mul(BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)), BP{k}),
        Z.mul_mul_pos.aux(xp, xn, yp, yn, k),
        Z.mul_mul_pos.aux(xp, xn, yn, yp, k))

law Z.mul_add_r:
  for +x: Z
  for +y: Z
  for +z: Z
  {Z.mul(x, Z.add(y, z)) == Z.add(Z.mul(x, y), Z.mul(x, z)) : Z}

def Z.mul_add_r(x, y, z):
  match x y z:
    case Z{xp, xn} Z{yp, yn} Z{zp, zn}:
      eP = Equal.trans(BNat,
        BNat.add(BNat.mul(xp, BNat.add(yp, zp)), BNat.mul(xn, BNat.add(yn, zn))),
        BNat.add(BNat.add(BNat.mul(xp, yp), BNat.mul(xp, zp)), BNat.add(BNat.mul(xn, yn), BNat.mul(xn, zn))),
        BNat.add(BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), BNat.add(BNat.mul(xp, zp), BNat.mul(xn, zn))),
        Equal.trans(BNat,
          BNat.add(BNat.mul(xp, BNat.add(yp, zp)), BNat.mul(xn, BNat.add(yn, zn))),
          BNat.add(BNat.add(BNat.mul(xp, yp), BNat.mul(xp, zp)), BNat.mul(xn, BNat.add(yn, zn))),
          BNat.add(BNat.add(BNat.mul(xp, yp), BNat.mul(xp, zp)), BNat.add(BNat.mul(xn, yn), BNat.mul(xn, zn))),
          Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(xn, BNat.add(yn, zn))), BNat.mul(xp, BNat.add(yp, zp)), BNat.add(BNat.mul(xp, yp), BNat.mul(xp, zp)), BNat.mul_add_r(xp, yp, zp)),
          Equal.cong(BNat, BNat, t => BNat.add(BNat.add(BNat.mul(xp, yp), BNat.mul(xp, zp)), t), BNat.mul(xn, BNat.add(yn, zn)), BNat.add(BNat.mul(xn, yn), BNat.mul(xn, zn)), BNat.mul_add_r(xn, yn, zn))),
        BNat.add4(BNat.mul(xp, yp), BNat.mul(xp, zp), BNat.mul(xn, yn), BNat.mul(xn, zn)))
      eN = Equal.trans(BNat,
        BNat.add(BNat.mul(xp, BNat.add(yn, zn)), BNat.mul(xn, BNat.add(yp, zp))),
        BNat.add(BNat.add(BNat.mul(xp, yn), BNat.mul(xp, zn)), BNat.add(BNat.mul(xn, yp), BNat.mul(xn, zp))),
        BNat.add(BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)), BNat.add(BNat.mul(xp, zn), BNat.mul(xn, zp))),
        Equal.trans(BNat,
          BNat.add(BNat.mul(xp, BNat.add(yn, zn)), BNat.mul(xn, BNat.add(yp, zp))),
          BNat.add(BNat.add(BNat.mul(xp, yn), BNat.mul(xp, zn)), BNat.mul(xn, BNat.add(yp, zp))),
          BNat.add(BNat.add(BNat.mul(xp, yn), BNat.mul(xp, zn)), BNat.add(BNat.mul(xn, yp), BNat.mul(xn, zp))),
          Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(xn, BNat.add(yp, zp))), BNat.mul(xp, BNat.add(yn, zn)), BNat.add(BNat.mul(xp, yn), BNat.mul(xp, zn)), BNat.mul_add_r(xp, yn, zn)),
          Equal.cong(BNat, BNat, t => BNat.add(BNat.add(BNat.mul(xp, yn), BNat.mul(xp, zn)), t), BNat.mul(xn, BNat.add(yp, zp)), BNat.add(BNat.mul(xn, yp), BNat.mul(xn, zp)), BNat.mul_add_r(xn, yp, zp))),
        BNat.add4(BNat.mul(xp, yn), BNat.mul(xp, zn), BNat.mul(xn, yp), BNat.mul(xn, zp)))
      Z.mk_cong(
        BNat.add(BNat.mul(xp, BNat.add(yp, zp)), BNat.mul(xn, BNat.add(yn, zn))),
        BNat.add(BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), BNat.add(BNat.mul(xp, zp), BNat.mul(xn, zn))),
        BNat.add(BNat.mul(xp, BNat.add(yn, zn)), BNat.mul(xn, BNat.add(yp, zp))),
        BNat.add(BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)), BNat.add(BNat.mul(xp, zn), BNat.mul(xn, zp))),
        eP, eN)

def Z.mul_assoc.aux(+xp: BNat, +xn: BNat, +yp: BNat, +yn: BNat, +zp: BNat, +zn: BNat) -> {BNat.add(BNat.mul(BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), zp), BNat.mul(BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)), zn)) == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}:
  %Equal.sym(BNat, BNat.mul(BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), zp), BNat.add(BNat.mul(BNat.mul(xp, yp), zp), BNat.mul(BNat.mul(xn, yn), zp)), BNat.mul_add_l(BNat.mul(xp, yp), BNat.mul(xn, yn), zp)) : {BNat.add(_, BNat.mul(BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)), zn)) == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)), zn), BNat.add(BNat.mul(BNat.mul(xp, yn), zn), BNat.mul(BNat.mul(xn, yp), zn)), BNat.mul_add_l(BNat.mul(xp, yn), BNat.mul(xn, yp), zn)) : {BNat.add(BNat.add(BNat.mul(BNat.mul(xp, yp), zp), BNat.mul(BNat.mul(xn, yn), zp)), _) == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}
  %Equal.sym(BNat, BNat.add(BNat.add(BNat.mul(BNat.mul(xp, yp), zp), BNat.mul(BNat.mul(xn, yn), zp)), BNat.add(BNat.mul(BNat.mul(xp, yn), zn), BNat.mul(BNat.mul(xn, yp), zn))), BNat.add(BNat.add(BNat.mul(BNat.mul(xp, yp), zp), BNat.mul(BNat.mul(xp, yn), zn)), BNat.add(BNat.mul(BNat.mul(xn, yn), zp), BNat.mul(BNat.mul(xn, yp), zn))), BNat.add4(BNat.mul(BNat.mul(xp, yp), zp), BNat.mul(BNat.mul(xn, yn), zp), BNat.mul(BNat.mul(xp, yn), zn), BNat.mul(BNat.mul(xn, yp), zn))) : {_ == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.mul(xp, yp), zp), BNat.mul(xp, BNat.mul(yp, zp)), BNat.mul_assoc(xp, yp, zp)) : {BNat.add(BNat.add(_, BNat.mul(BNat.mul(xp, yn), zn)), BNat.add(BNat.mul(BNat.mul(xn, yn), zp), BNat.mul(BNat.mul(xn, yp), zn))) == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.mul(xp, yn), zn), BNat.mul(xp, BNat.mul(yn, zn)), BNat.mul_assoc(xp, yn, zn)) : {BNat.add(BNat.add(BNat.mul(xp, BNat.mul(yp, zp)), _), BNat.add(BNat.mul(BNat.mul(xn, yn), zp), BNat.mul(BNat.mul(xn, yp), zn))) == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}
  %BNat.mul_add_r(xp, BNat.mul(yp, zp), BNat.mul(yn, zn)) : {BNat.add(_, BNat.add(BNat.mul(BNat.mul(xn, yn), zp), BNat.mul(BNat.mul(xn, yp), zn))) == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}
  %Equal.sym(BNat, BNat.add(BNat.mul(BNat.mul(xn, yn), zp), BNat.mul(BNat.mul(xn, yp), zn)), BNat.add(BNat.mul(BNat.mul(xn, yp), zn), BNat.mul(BNat.mul(xn, yn), zp)), BNat.add_comm(BNat.mul(BNat.mul(xn, yn), zp), BNat.mul(BNat.mul(xn, yp), zn))) : {BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), _) == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.mul(xn, yp), zn), BNat.mul(xn, BNat.mul(yp, zn)), BNat.mul_assoc(xn, yp, zn)) : {BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.add(_, BNat.mul(BNat.mul(xn, yn), zp))) == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.mul(xn, yn), zp), BNat.mul(xn, BNat.mul(yn, zp)), BNat.mul_assoc(xn, yn, zp)) : {BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.add(BNat.mul(xn, BNat.mul(yp, zn)), _)) == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}
  %BNat.mul_add_r(xn, BNat.mul(yp, zn), BNat.mul(yn, zp)) : {BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), _) == BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))) : BNat}
  {==}

law Z.mul_assoc:
  for +x: Z
  for +y: Z
  for +z: Z
  {Z.mul(Z.mul(x, y), z) == Z.mul(x, Z.mul(y, z)) : Z}

def Z.mul_assoc(x, y, z):
  match x y z:
    case Z{xp, xn} Z{yp, yn} Z{zp, zn}:
      Z.mk_cong(
        BNat.add(BNat.mul(BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), zp), BNat.mul(BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)), zn)),
        BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn))), BNat.mul(xn, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp)))),
        BNat.add(BNat.mul(BNat.add(BNat.mul(xp, yp), BNat.mul(xn, yn)), zn), BNat.mul(BNat.add(BNat.mul(xp, yn), BNat.mul(xn, yp)), zp)),
        BNat.add(BNat.mul(xp, BNat.add(BNat.mul(yp, zn), BNat.mul(yn, zp))), BNat.mul(xn, BNat.add(BNat.mul(yp, zp), BNat.mul(yn, zn)))),
        Z.mul_assoc.aux(xp, xn, yp, yn, zp, zn),
        Z.mul_assoc.aux(xp, xn, yp, yn, zn, zp))

law Z.mul_of_pos:
  for +x: Z
  for +k: Pos
  {Z.mul(x, Z.of_pos(k)) == Z.mul_pos(k, x) : Z}

def Z.mul_of_pos(x, k):
  match x:
    case Z{xp, xn}:
      Z.mk_cong(
        BNat.add(BNat.mul(xp, BP{k}), BNat.mul(xn, BZ{})), BNat.mul(xp, BP{k}),
        BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, BP{k})), BNat.mul(xn, BP{k}),
        Equal.trans(BNat, BNat.add(BNat.mul(xp, BP{k}), BNat.mul(xn, BZ{})), BNat.add(BNat.mul(xp, BP{k}), BZ{}), BNat.mul(xp, BP{k}), Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(xp, BP{k}), t), BNat.mul(xn, BZ{}), BZ{}, BNat.mul_zero_r(xn)), BNat.add_zero_r(BNat.mul(xp, BP{k}))),
        Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(xn, BP{k})), BNat.mul(xp, BZ{}), BZ{}, BNat.mul_zero_r(xp)))

def Z.norm.pos(+p: Pos, +n: Pos, w: Pos.CmpContWitness<EQ{}, p, n>) -> Z:
  match w:
    case CCLT{ExIntro{k, _}, _}:
      Z{BZ{}, BP{k}}
    case CCEQ{_, _}:
      Z{BZ{}, BZ{}}
    case CCGT{ExIntro{k, _}, _}:
      Z{BP{k}, BZ{}}

def Z.norm(+x: Z) -> Z:
  match x:
    case Z{BZ{}, n}:
      Z{BZ{}, n}
    case Z{BP{p}, BZ{}}:
      Z{BP{p}, BZ{}}
    case Z{BP{p}, BP{n}}:
      Z.norm.pos(p, n, Pos.cmp_cont_witness(p, n, EQ{}))

def Z.norm_eq.pos(+p: Pos, +n: Pos, w: Pos.CmpContWitness<EQ{}, p, n>) -> Z.eq(Z.norm.pos(p, n, w), Z{BP{p}, BP{n}}):
  match w:
    case CCLT{ExIntro{k, e}, _}:
      Equal.cong(Pos, BNat, t => BP{t}, n, Pos.add(p, k), Equal.sym(Pos, Pos.add(p, k), n, e))
    case CCEQ{e, _}:
      Equal.cong(Pos, BNat, t => BP{t}, n, p, Equal.sym(Pos, p, n, e))
    case CCGT{ExIntro{k, e}, _}:
      Equal.cong(Pos, BNat, t => BP{t}, Pos.add(k, n), p, Equal.trans(Pos, Pos.add(k, n), Pos.add(n, k), p, Pos.add_comm(k, n), e))

def Z.norm_eq(+x: Z) -> Z.eq(Z.norm(x), x):
  match x:
    case Z{BZ{}, n}:
      {==}
    case Z{BP{p}, BZ{}}:
      {==}
    case Z{BP{p}, BP{n}}:
      Z.norm_eq.pos(p, n, Pos.cmp_cont_witness(p, n, EQ{}))


# ----------------------------------------------------------------------------
# 5. Exact Rational Numbers (`Q`) & Ordered Field Laws
# ----------------------------------------------------------------------------

type Q is Data:
  Q{num: Z, den: Pos}

def Q.num(q: Q) -> Z:
  Q{num, _} = q
  num

def Q.den(q: Q) -> Pos:
  Q{_, den} = q
  den

def Q.of_z(z: Z) -> Q: Q{z, P1{}}
def Q.of_bnat(k: BNat) -> Q: Q{Z.of_bnat(k), P1{}}
def Q.of_pos(p: Pos) -> Q: Q{Z.of_pos(p), P1{}}

def Q.zero() -> Q: Q{Z.zero(), P1{}}
def Q.one() -> Q: Q{Z.one(), P1{}}
def Q.two() -> Q: Q.of_pos(Pos.two())
def Q.three() -> Q: Q.of_pos(Pos.three())
def Q.four() -> Q: Q.of_pos(Pos.four())
def Q.five() -> Q: Q.of_pos(Pos.five())
def Q.half() -> Q: Q{Z.one(), Pos.two()}

def Q.neg(a: Q) -> Q:
  Q{num, den} = a
  Q{Z.neg(num), den}

def Q.neg_one() -> Q: Q.neg(Q.one())
def Q.neg_two() -> Q: Q.neg(Q.two())
def Q.neg_four() -> Q: Q.neg(Q.four())

def Q.add(+a: Q, +b: Q) -> Q:
  Q{an, ad} = a
  Q{bn, bd} = b
  Q{Z.add(Z.mul_pos(bd, an), Z.mul_pos(ad, bn)), Pos.mul(ad, bd)}

def Q.sub(+a: Q, +b: Q) -> Q:
  Q.add(a, Q.neg(b))

def Q.mul(+a: Q, +b: Q) -> Q:
  Q{an, ad} = a
  Q{bn, bd} = b
  Q{Z.mul(an, bn), Pos.mul(ad, bd)}

def Q.sq(+x: Q) -> Q:
  Q.mul(x, x)

def Q.sum(xs: List<&2, Q>) -> Q:
  match xs:
    case Nil{}:
      Q.zero()
    case Con{x, rest}:
      Q.add(x, Q.sum(rest))

def Q.eq(+a: Q, +b: Q) -> Data:
  Z.eq(Z.mul_pos(Q.den(b), Q.num(a)), Z.mul_pos(Q.den(a), Q.num(b)))

def Q.le(+a: Q, +b: Q) -> Data:
  Z.le(Z.mul_pos(Q.den(b), Q.num(a)), Z.mul_pos(Q.den(a), Q.num(b)))

def Q.lt(+a: Q, +b: Q) -> Data:
  Z.lt(Z.mul_pos(Q.den(b), Q.num(a)), Z.mul_pos(Q.den(a), Q.num(b)))

def Q.pos(+a: Q) -> Data:
  Q.lt(Q.zero(), a)

def Q.nonneg(+a: Q) -> Data:
  Q.le(Q.zero(), a)

def Q.dec_le(+a: Q, +b: Q) -> Bool:
  Q{Z{ap, an}, ad} = a
  Q{Z{bp, bn}, bd} = b
  BNat.dec_le(
    BNat.add(BNat.mul(ap, BP{bd}), BNat.mul(bn, BP{ad})),
    BNat.add(BNat.mul(bp, BP{ad}), BNat.mul(an, BP{bd})))

def Q.is_zero(+a: Q) -> Bool:
  Q{Z{ap, an}, _} = a
  BNat.is_eq(ap, an)

def Q.le_of_dec(+a: Q, +b: Q, h: {Q.dec_le(a, b) == True{} : Bool}) -> Q.le(a, b):
  match a b h:
    case Q{Z{ap, an}, ad} Q{Z{bp, bn}, bd} h:
      BNat.le_of_dec(
        BNat.add(BNat.mul(ap, BP{bd}), BNat.mul(bn, BP{ad})),
        BNat.add(BNat.mul(bp, BP{ad}), BNat.mul(an, BP{bd})),
        h)

def Q.lt_of_dec(+a: Q, +b: Q, h: {Q.dec_le(b, a) == False{} : Bool}) -> Q.lt(a, b):
  match a b h:
    case Q{Z{ap, an}, ad} Q{Z{bp, bn}, bd} h:
      BNat.lt_of_dec(
        BNat.add(BNat.mul(ap, BP{bd}), BNat.mul(bn, BP{ad})),
        BNat.add(BNat.mul(bp, BP{ad}), BNat.mul(an, BP{bd})),
        h)

def Q.eq_zero_of_is_zero(+a: Q, h: {Q.is_zero(a) == True{} : Bool}) -> Q.eq(a, Q.zero()):
  match a h:
    case Q{Z{ap, an}, ad} h:
      e = BNat.eq_of_is_eq(ap, an, h)
      e1 = Equal.trans(BNat, BNat.add(BNat.mul(ap, BP{P1{}}), BZ{}), BNat.mul(ap, BP{P1{}}), ap, BNat.add_zero_r(BNat.mul(ap, BP{P1{}})), BNat.mul_one_r(ap))
      e2 = Equal.sym(BNat, BNat.mul(an, BP{P1{}}), an, BNat.mul_one_r(an))
      Equal.trans(BNat, BNat.add(BNat.mul(ap, BP{P1{}}), BZ{}), ap, BNat.mul(an, BP{P1{}}), e1, Equal.trans(BNat, ap, an, BNat.mul(an, BP{P1{}}), e, e2))

# Compact exact normalizer for `Q` (power-of-2 reduction + sign cancellation + zero-den reset)

def Q.div2_loop(d: Pos, p: Pos) -> PAnd<&2, &2, Pos, Pos>:
  match d p:
    case P0{d2} P0{p2}:
      Q.div2_loop(d2, p2)
    case d p:
      AndIntro{p, d}

def Q.pp_fst(pr: PAnd<&2, &2, Pos, Pos>) -> Pos:
  AndIntro{a, _} = pr
  a

def Q.pp_snd(pr: PAnd<&2, &2, Pos, Pos>) -> Pos:
  AndIntro{_, b} = pr
  b

def Q.div2_loop_eq(+d: Pos, +p: Pos) -> {Pos.mul(Q.pp_fst(Q.div2_loop(d, p)), d) == Pos.mul(p, Q.pp_snd(Q.div2_loop(d, p))) : Pos}:
  match d p:
    case P1{} p:
      {==}
    case PI{d2} p:
      {==}
    case P0{d2} P1{}:
      {==}
    case P0{d2} PI{p2}:
      {==}
    case P0{d2} P0{p2}:
      ih = Q.div2_loop_eq(d2, p2)
      +p1 = Q.pp_fst(Q.div2_loop(d2, p2))
      +d1 = Q.pp_snd(Q.div2_loop(d2, p2))
      s1 = Pos.mul_double_r(p1, d2)
      s2 = Equal.cong(Pos, Pos, t => P0{t}, Pos.mul(p1, d2), Pos.mul(p2, d1), ih)
      Equal.trans(Pos, Pos.mul(p1, P0{d2}), P0{Pos.mul(p1, d2)}, P0{Pos.mul(p2, d1)}, s1, s2)

def Q.norm_z(+z: Z, +d: Pos) -> Q:
  match z:
    case Z{BZ{}, BZ{}}:
      Q.zero()
    case Z{BP{p}, BZ{}}:
      +pr = Q.div2_loop(d, p)
      Q{Z{BP{Q.pp_fst(pr)}, BZ{}}, Q.pp_snd(pr)}
    case Z{BZ{}, BP{n}}:
      +pr = Q.div2_loop(d, n)
      Q{Z{BZ{}, BP{Q.pp_fst(pr)}}, Q.pp_snd(pr)}
    case Z{BP{p}, BP{n}}:
      Q{Z{BP{p}, BP{n}}, d}

def Q.norm(+q: Q) -> Q:
  Q{num, den} = q
  Q.norm_z(Z.norm(num), den)

def Q.norm_z_eq(+z: Z, +d: Pos) -> Q.eq(Q.norm_z(z, d), Q{z, d}):
  match z:
    case Z{BZ{}, BZ{}}:
      {==}
    case Z{BP{p}, BZ{}}:
      e = Q.div2_loop_eq(d, p)
      +p2 = Q.pp_fst(Q.div2_loop(d, p))
      +d2 = Q.pp_snd(Q.div2_loop(d, p))
      e1 = BNat.add_zero_r(BP{Pos.mul(p2, d)})
      e2 = Equal.cong(Pos, BNat, t => BP{t}, Pos.mul(p2, d), Pos.mul(p, d2), e)
      e3 = Equal.sym(BNat, BNat.add(BP{Pos.mul(p, d2)}, BZ{}), BP{Pos.mul(p, d2)}, BNat.add_zero_r(BP{Pos.mul(p, d2)}))
      Equal.trans(BNat, BNat.add(BP{Pos.mul(p2, d)}, BZ{}), BP{Pos.mul(p2, d)}, BNat.add(BP{Pos.mul(p, d2)}, BZ{}), e1, Equal.trans(BNat, BP{Pos.mul(p2, d)}, BP{Pos.mul(p, d2)}, BNat.add(BP{Pos.mul(p, d2)}, BZ{}), e2, e3))
    case Z{BZ{}, BP{n}}:
      e = Q.div2_loop_eq(d, n)
      +n2 = Q.pp_fst(Q.div2_loop(d, n))
      +d2 = Q.pp_snd(Q.div2_loop(d, n))
      Equal.cong(Pos, BNat, t => BP{t}, Pos.mul(n, d2), Pos.mul(n2, d), Equal.sym(Pos, Pos.mul(n2, d), Pos.mul(n, d2), e))
    case Z{BP{p}, BP{n}}:
      Z.eq_refl(Z.mul_pos(d, Z{BP{p}, BP{n}}))

def Q.eq_refl(+a: Q) -> Q.eq(a, a):
  Z.eq_refl(Z.mul_pos(Q.den(a), Q.num(a)))

def Q.eq_sym(+a: Q, +b: Q, h: Q.eq(a, b)) -> Q.eq(b, a):
  Z.eq_sym(Z.mul_pos(Q.den(b), Q.num(a)), Z.mul_pos(Q.den(a), Q.num(b)), h)

def Q.le_refl(+a: Q) -> Q.le(a, a):
  Z.le_refl(Z.mul_pos(Q.den(a), Q.num(a)))

def Q.le_of_eq(+a: Q, +b: Q, h: Q.eq(a, b)) -> Q.le(a, b):
  Z.le_of_eq(Z.mul_pos(Q.den(b), Q.num(a)), Z.mul_pos(Q.den(a), Q.num(b)), h)

def Q.le_antisymm(+a: Q, +b: Q, h1: Q.le(a, b), h2: Q.le(b, a)) -> Q.eq(a, b):
  Z.le_antisymm(Z.mul_pos(Q.den(b), Q.num(a)), Z.mul_pos(Q.den(a), Q.num(b)), h1, h2)

def Q.le_trans(+a: Q, +b: Q, +c: Q, h1: Q.le(a, b), h2: Q.le(b, c)) -> Q.le(a, c):
  +an = Q.num(a)
  +ad = Q.den(a)
  +bn = Q.num(b)
  +bd = Q.den(b)
  +cn = Q.num(c)
  +cd = Q.den(c)
  s1 = Z.le_mul_pos(cd, Z.mul_pos(bd, an), Z.mul_pos(ad, bn), h1)
  s2 = Z.le_mul_pos(ad, Z.mul_pos(cd, bn), Z.mul_pos(bd, cn), h2)
  s1p = Z.le_rw(
    Z.mul_pos(cd, Z.mul_pos(bd, an)), Z.mul_pos(cd, Z.mul_pos(bd, an)),
    Z.mul_pos(cd, Z.mul_pos(ad, bn)), Z.mul_pos(ad, Z.mul_pos(cd, bn)),
    {==}, Z.mul_pos_comm(ad, cd, bn), s1)
  s3 = Z.le_trans(Z.mul_pos(cd, Z.mul_pos(bd, an)), Z.mul_pos(ad, Z.mul_pos(cd, bn)), Z.mul_pos(ad, Z.mul_pos(bd, cn)), s1p, s2)
  s4 = Z.le_rw(
    Z.mul_pos(cd, Z.mul_pos(bd, an)), Z.mul_pos(bd, Z.mul_pos(cd, an)),
    Z.mul_pos(ad, Z.mul_pos(bd, cn)), Z.mul_pos(bd, Z.mul_pos(ad, cn)),
    Z.mul_pos_comm(bd, cd, an), Z.mul_pos_comm(bd, ad, cn), s3)
  Z.le_mul_pos_cancel(bd, Z.mul_pos(cd, an), Z.mul_pos(ad, cn), s4)

def Q.eq_trans(+a: Q, +b: Q, +c: Q, +h1: Q.eq(a, b), +h2: Q.eq(b, c)) -> Q.eq(a, c):
  Q.le_antisymm(a, c,
    Q.le_trans(a, b, c, Q.le_of_eq(a, b, h1), Q.le_of_eq(b, c, h2)),
    Q.le_trans(c, b, a, Q.le_of_eq(c, b, Q.eq_sym(b, c, h2)), Q.le_of_eq(b, a, Q.eq_sym(a, b, h1))))

def Q.norm_eq(+q: Q) -> Q.eq(Q.norm(q), q):
  match q:
    case Q{num, den}:
      h1 = Q.norm_z_eq(Z.norm(num), den)
      h2 = Z.eq_mul_pos(den, Z.norm(num), num, Z.norm_eq(num))
      Q.eq_trans(Q.norm_z(Z.norm(num), den), Q{Z.norm(num), den}, Q{num, den}, h1, h2)

def Q.le_rw(+a: Q, +a2: Q, +b: Q, +b2: Q, ha: Q.eq(a, a2), hb: Q.eq(b, b2), h: Q.le(a, b)) -> Q.le(a2, b2):
  Q.le_trans(a2, a, b2, Q.le_of_eq(a2, a, Q.eq_sym(a, a2, ha)), Q.le_trans(a, b, b2, h, Q.le_of_eq(b, b2, hb)))

def Q.le_of_lt(+a: Q, +b: Q, h: Q.lt(a, b)) -> Q.le(a, b):
  BNat.le_of_lt(
    BNat.add(Z.p(Z.mul_pos(Q.den(b), Q.num(a))), Z.n(Z.mul_pos(Q.den(a), Q.num(b)))),
    BNat.add(Z.p(Z.mul_pos(Q.den(a), Q.num(b))), Z.n(Z.mul_pos(Q.den(b), Q.num(a)))),
    h)

def Q.tri(+a: Q, +b: Q) -> POr<&2, &2, Q.lt(a, b), POr<&2, &2, Q.eq(a, b), Q.lt(b, a)>>:
  Z.tri(Z.mul_pos(Q.den(b), Q.num(a)), Z.mul_pos(Q.den(a), Q.num(b)))

def Q.lt_not_le(+a: Q, +b: Q, hlt: Q.lt(a, b), hle: Q.le(b, a)) -> Empty:
  +x = BNat.add(Z.p(Z.mul_pos(Q.den(b), Q.num(a))), Z.n(Z.mul_pos(Q.den(a), Q.num(b))))
  +y = BNat.add(Z.p(Z.mul_pos(Q.den(a), Q.num(b))), Z.n(Z.mul_pos(Q.den(b), Q.num(a))))
  BNat.lt_irrefl(x, BNat.le_trans(BNat.succ(x), y, x, hlt, hle))

def Q.lt_of_le_ne.go(+a: Q, +b: Q, hle: Q.le(a, b), hne: Not(Q.eq(a, b)), t: POr<&2, &2, Q.lt(a, b), POr<&2, &2, Q.eq(a, b), Q.lt(b, a)>>) -> Q.lt(a, b):
  match t:
    case OrL{hlt}:
      hlt
    case OrR{OrL{heq}}:
      Empty.elim(Q.lt(a, b), hne(heq))
    case OrR{OrR{hgt}}:
      Empty.elim(Q.lt(a, b), Q.lt_not_le(b, a, hgt, hle))

def Q.lt_of_le_ne(+a: Q, +b: Q, hle: Q.le(a, b), hne: Not(Q.eq(a, b))) -> Q.lt(a, b):
  Q.lt_of_le_ne.go(a, b, hle, hne, Q.tri(a, b))

def Q.lt_rw.go(+a: Q, +a2: Q, +b: Q, +b2: Q, ha: Q.eq(a, a2), hb: Q.eq(b, b2), h: Q.lt(a, b), t: POr<&2, &2, Q.lt(a2, b2), POr<&2, &2, Q.eq(a2, b2), Q.lt(b2, a2)>>) -> Q.lt(a2, b2):
  match t:
    case OrL{hlt}:
      hlt
    case OrR{OrL{heq}}:
      hba = Q.le_of_eq(b, a, Q.eq_trans(b, b2, a, hb, Q.eq_trans(b2, a2, a, Q.eq_sym(a2, b2, heq), Q.eq_sym(a, a2, ha))))
      Empty.elim(Q.lt(a2, b2), Q.lt_not_le(a, b, h, hba))
    case OrR{OrR{hgt}}:
      hba = Q.le_trans(b, b2, a, Q.le_of_eq(b, b2, hb), Q.le_trans(b2, a2, a, Q.le_of_lt(b2, a2, hgt), Q.le_of_eq(a2, a, Q.eq_sym(a, a2, ha))))
      Empty.elim(Q.lt(a2, b2), Q.lt_not_le(a, b, h, hba))

def Q.lt_rw(+a: Q, +a2: Q, +b: Q, +b2: Q, ha: Q.eq(a, a2), hb: Q.eq(b, b2), h: Q.lt(a, b)) -> Q.lt(a2, b2):
  Q.lt_rw.go(a, a2, b, b2, ha, hb, h, Q.tri(a2, b2))

def Q.le_lt_trans.go(+a: Q, +b: Q, +c: Q, hab: Q.le(a, b), hbc: Q.lt(b, c), t: POr<&2, &2, Q.lt(a, c), POr<&2, &2, Q.eq(a, c), Q.lt(c, a)>>) -> Q.lt(a, c):
  match t:
    case OrL{hlt}:
      hlt
    case OrR{OrL{heq}}:
      Empty.elim(Q.lt(a, c), Q.lt_not_le(b, c, hbc, Q.le_trans(c, a, b, Q.le_of_eq(c, a, Q.eq_sym(a, c, heq)), hab)))
    case OrR{OrR{hgt}}:
      Empty.elim(Q.lt(a, c), Q.lt_not_le(b, c, hbc, Q.le_trans(c, a, b, Q.le_of_lt(c, a, hgt), hab)))

def Q.le_lt_trans(+a: Q, +b: Q, +c: Q, hab: Q.le(a, b), hbc: Q.lt(b, c)) -> Q.lt(a, c):
  Q.le_lt_trans.go(a, b, c, hab, hbc, Q.tri(a, c))

def Q.lt_le_trans.go(+a: Q, +b: Q, +c: Q, hab: Q.lt(a, b), hbc: Q.le(b, c), t: POr<&2, &2, Q.lt(a, c), POr<&2, &2, Q.eq(a, c), Q.lt(c, a)>>) -> Q.lt(a, c):
  match t:
    case OrL{hlt}:
      hlt
    case OrR{OrL{heq}}:
      Empty.elim(Q.lt(a, c), Q.lt_not_le(a, b, hab, Q.le_trans(b, c, a, hbc, Q.le_of_eq(c, a, Q.eq_sym(a, c, heq)))))
    case OrR{OrR{hgt}}:
      Empty.elim(Q.lt(a, c), Q.lt_not_le(a, b, hab, Q.le_trans(b, c, a, hbc, Q.le_of_lt(c, a, hgt))))

def Q.lt_le_trans(+a: Q, +b: Q, +c: Q, hab: Q.lt(a, b), hbc: Q.le(b, c)) -> Q.lt(a, c):
  Q.lt_le_trans.go(a, b, c, hab, hbc, Q.tri(a, c))

def Q.le_add_le(+a: Q, +b: Q, +c: Q, +d: Q, h1: Q.le(a, b), h2: Q.le(c, d)) -> Q.le(Q.add(a, c), Q.add(b, d)):
  match a b c d h1 h2:
    case Q{an, ad} Q{bn, bd} Q{cn, cd} Q{dn, dd} h1 h2:
      +cdP = Pos.mul(cd, dd)
      +abP = Pos.mul(ad, bd)
      sumLe = Z.le_add_le(
        Z.mul_pos(cdP, Z.mul_pos(bd, an)), Z.mul_pos(cdP, Z.mul_pos(ad, bn)),
        Z.mul_pos(abP, Z.mul_pos(dd, cn)), Z.mul_pos(abP, Z.mul_pos(cd, dn)),
        Z.le_mul_pos(cdP, Z.mul_pos(bd, an), Z.mul_pos(ad, bn), h1),
        Z.le_mul_pos(abP, Z.mul_pos(dd, cn), Z.mul_pos(cd, dn), h2))
      eL1 = Equal.trans(Z,
        Z.mul_pos(cdP, Z.mul_pos(bd, an)),
        Z.mul_pos(Pos.mul(bd, cdP), an),
        Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(cd, an)),
        Z.mul_pos_assoc(bd, cdP, an),
        Equal.trans(Z,
          Z.mul_pos(Pos.mul(bd, cdP), an),
          Z.mul_pos(Pos.mul(cd, Pos.mul(bd, dd)), an),
          Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(cd, an)),
          Equal.cong(Pos, Z, t => Z.mul_pos(t, an), Pos.mul(bd, cdP), Pos.mul(cd, Pos.mul(bd, dd)),
            Equal.trans(Pos, Pos.mul(bd, Pos.mul(cd, dd)), Pos.mul(Pos.mul(bd, cd), dd), Pos.mul(cd, Pos.mul(bd, dd)),
              Equal.sym(Pos, Pos.mul(Pos.mul(bd, cd), dd), Pos.mul(bd, Pos.mul(cd, dd)), Pos.mul_assoc(bd, cd, dd)),
              Equal.trans(Pos, Pos.mul(Pos.mul(bd, cd), dd), Pos.mul(Pos.mul(cd, bd), dd), Pos.mul(cd, Pos.mul(bd, dd)),
                Equal.cong(Pos, Pos, t => Pos.mul(t, dd), Pos.mul(bd, cd), Pos.mul(cd, bd), Pos.mul_comm(bd, cd)),
                Pos.mul_assoc(cd, bd, dd)))),
          Equal.sym(Z, Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(cd, an)), Z.mul_pos(Pos.mul(cd, Pos.mul(bd, dd)), an), Z.mul_pos_assoc(cd, Pos.mul(bd, dd), an))))
      eL2 = Equal.trans(Z,
        Z.mul_pos(abP, Z.mul_pos(dd, cn)),
        Z.mul_pos(Pos.mul(dd, abP), cn),
        Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(ad, cn)),
        Z.mul_pos_assoc(dd, abP, cn),
        Equal.trans(Z,
          Z.mul_pos(Pos.mul(dd, abP), cn),
          Z.mul_pos(Pos.mul(ad, Pos.mul(bd, dd)), cn),
          Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(ad, cn)),
          Equal.cong(Pos, Z, t => Z.mul_pos(t, cn), Pos.mul(dd, abP), Pos.mul(ad, Pos.mul(bd, dd)),
            Equal.trans(Pos, Pos.mul(dd, abP), Pos.mul(abP, dd), Pos.mul(ad, Pos.mul(bd, dd)),
              Pos.mul_comm(dd, abP), Pos.mul_assoc(ad, bd, dd))),
          Equal.sym(Z, Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(ad, cn)), Z.mul_pos(Pos.mul(ad, Pos.mul(bd, dd)), cn), Z.mul_pos_assoc(ad, Pos.mul(bd, dd), cn))))
      eR1 = Equal.trans(Z,
        Z.mul_pos(cdP, Z.mul_pos(ad, bn)),
        Z.mul_pos(Pos.mul(ad, cdP), bn),
        Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(dd, bn)),
        Z.mul_pos_assoc(ad, cdP, bn),
        Equal.trans(Z,
          Z.mul_pos(Pos.mul(ad, cdP), bn),
          Z.mul_pos(Pos.mul(dd, Pos.mul(ad, cd)), bn),
          Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(dd, bn)),
          Equal.cong(Pos, Z, t => Z.mul_pos(t, bn), Pos.mul(ad, cdP), Pos.mul(dd, Pos.mul(ad, cd)),
            Equal.trans(Pos, Pos.mul(ad, Pos.mul(cd, dd)), Pos.mul(Pos.mul(ad, cd), dd), Pos.mul(dd, Pos.mul(ad, cd)),
              Equal.sym(Pos, Pos.mul(Pos.mul(ad, cd), dd), Pos.mul(ad, Pos.mul(cd, dd)), Pos.mul_assoc(ad, cd, dd)),
              Pos.mul_comm(Pos.mul(ad, cd), dd))),
          Equal.sym(Z, Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(dd, bn)), Z.mul_pos(Pos.mul(dd, Pos.mul(ad, cd)), bn), Z.mul_pos_assoc(dd, Pos.mul(ad, cd), bn))))
      eR2 = Equal.trans(Z,
        Z.mul_pos(abP, Z.mul_pos(cd, dn)),
        Z.mul_pos(Pos.mul(cd, abP), dn),
        Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(bd, dn)),
        Z.mul_pos_assoc(cd, abP, dn),
        Equal.trans(Z,
          Z.mul_pos(Pos.mul(cd, abP), dn),
          Z.mul_pos(Pos.mul(bd, Pos.mul(ad, cd)), dn),
          Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(bd, dn)),
          Equal.cong(Pos, Z, t => Z.mul_pos(t, dn), Pos.mul(cd, abP), Pos.mul(bd, Pos.mul(ad, cd)),
            Equal.trans(Pos, Pos.mul(cd, Pos.mul(ad, bd)), Pos.mul(Pos.mul(cd, ad), bd), Pos.mul(bd, Pos.mul(ad, cd)),
              Equal.sym(Pos, Pos.mul(Pos.mul(cd, ad), bd), Pos.mul(cd, Pos.mul(ad, bd)), Pos.mul_assoc(cd, ad, bd)),
              Equal.trans(Pos, Pos.mul(Pos.mul(cd, ad), bd), Pos.mul(Pos.mul(ad, cd), bd), Pos.mul(bd, Pos.mul(ad, cd)),
                Equal.cong(Pos, Pos, t => Pos.mul(t, bd), Pos.mul(cd, ad), Pos.mul(ad, cd), Pos.mul_comm(cd, ad)),
                Pos.mul_comm(Pos.mul(ad, cd), bd)))),
          Equal.sym(Z, Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(bd, dn)), Z.mul_pos(Pos.mul(bd, Pos.mul(ad, cd)), dn), Z.mul_pos_assoc(bd, Pos.mul(ad, cd), dn))))
      hL = Equal.trans(Z,
        Z.add(Z.mul_pos(cdP, Z.mul_pos(bd, an)), Z.mul_pos(abP, Z.mul_pos(dd, cn))),
        Z.add(Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(cd, an)), Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(ad, cn))),
        Z.mul_pos(Pos.mul(bd, dd), Z.add(Z.mul_pos(cd, an), Z.mul_pos(ad, cn))),
        Equal.trans(Z,
          Z.add(Z.mul_pos(cdP, Z.mul_pos(bd, an)), Z.mul_pos(abP, Z.mul_pos(dd, cn))),
          Z.add(Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(cd, an)), Z.mul_pos(abP, Z.mul_pos(dd, cn))),
          Z.add(Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(cd, an)), Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(ad, cn))),
          Equal.cong(Z, Z, t => Z.add(t, Z.mul_pos(abP, Z.mul_pos(dd, cn))), Z.mul_pos(cdP, Z.mul_pos(bd, an)), Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(cd, an)), eL1),
          Equal.cong(Z, Z, t => Z.add(Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(cd, an)), t), Z.mul_pos(abP, Z.mul_pos(dd, cn)), Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(ad, cn)), eL2)),
        Equal.sym(Z, Z.mul_pos(Pos.mul(bd, dd), Z.add(Z.mul_pos(cd, an), Z.mul_pos(ad, cn))), Z.add(Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(cd, an)), Z.mul_pos(Pos.mul(bd, dd), Z.mul_pos(ad, cn))), Z.mul_pos_add(Pos.mul(bd, dd), Z.mul_pos(cd, an), Z.mul_pos(ad, cn))))
      hR = Equal.trans(Z,
        Z.add(Z.mul_pos(cdP, Z.mul_pos(ad, bn)), Z.mul_pos(abP, Z.mul_pos(cd, dn))),
        Z.add(Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(dd, bn)), Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(bd, dn))),
        Z.mul_pos(Pos.mul(ad, cd), Z.add(Z.mul_pos(dd, bn), Z.mul_pos(bd, dn))),
        Equal.trans(Z,
          Z.add(Z.mul_pos(cdP, Z.mul_pos(ad, bn)), Z.mul_pos(abP, Z.mul_pos(cd, dn))),
          Z.add(Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(dd, bn)), Z.mul_pos(abP, Z.mul_pos(cd, dn))),
          Z.add(Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(dd, bn)), Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(bd, dn))),
          Equal.cong(Z, Z, t => Z.add(t, Z.mul_pos(abP, Z.mul_pos(cd, dn))), Z.mul_pos(cdP, Z.mul_pos(ad, bn)), Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(dd, bn)), eR1),
          Equal.cong(Z, Z, t => Z.add(Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(dd, bn)), t), Z.mul_pos(abP, Z.mul_pos(cd, dn)), Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(bd, dn)), eR2)),
        Equal.sym(Z, Z.mul_pos(Pos.mul(ad, cd), Z.add(Z.mul_pos(dd, bn), Z.mul_pos(bd, dn))), Z.add(Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(dd, bn)), Z.mul_pos(Pos.mul(ad, cd), Z.mul_pos(bd, dn))), Z.mul_pos_add(Pos.mul(ad, cd), Z.mul_pos(dd, bn), Z.mul_pos(bd, dn))))
      Z.le_rw(
        Z.add(Z.mul_pos(cdP, Z.mul_pos(bd, an)), Z.mul_pos(abP, Z.mul_pos(dd, cn))),
        Z.mul_pos(Pos.mul(bd, dd), Z.add(Z.mul_pos(cd, an), Z.mul_pos(ad, cn))),
        Z.add(Z.mul_pos(cdP, Z.mul_pos(ad, bn)), Z.mul_pos(abP, Z.mul_pos(cd, dn))),
        Z.mul_pos(Pos.mul(ad, cd), Z.add(Z.mul_pos(dd, bn), Z.mul_pos(bd, dn))),
        hL, hR, sumLe)

def Q.le_add_cancel_left(+a: Q, +b: Q, +c: Q, h: Q.le(Q.add(c, a), Q.add(c, b))) -> Q.le(a, b):
  match a b c h:
    case Q{an, ad} Q{bn, bd} Q{cn, cd} h:
      h1 = Z.le_rw(
        Z.mul_pos(Pos.mul(cd, bd), Z.add(Z.mul_pos(ad, cn), Z.mul_pos(cd, an))),
        Z.add(Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(ad, cn)), Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(cd, an))),
        Z.mul_pos(Pos.mul(cd, ad), Z.add(Z.mul_pos(bd, cn), Z.mul_pos(cd, bn))),
        Z.add(Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(bd, cn)), Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(cd, bn))),
        Z.mul_pos_add(Pos.mul(cd, bd), Z.mul_pos(ad, cn), Z.mul_pos(cd, an)),
        Z.mul_pos_add(Pos.mul(cd, ad), Z.mul_pos(bd, cn), Z.mul_pos(cd, bn)),
        h)
      eC = Equal.trans(Z,
        Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(ad, cn)),
        Z.mul_pos(Pos.mul(ad, Pos.mul(cd, bd)), cn),
        Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(bd, cn)),
        Z.mul_pos_assoc(ad, Pos.mul(cd, bd), cn),
        Equal.trans(Z,
          Z.mul_pos(Pos.mul(ad, Pos.mul(cd, bd)), cn),
          Z.mul_pos(Pos.mul(bd, Pos.mul(cd, ad)), cn),
          Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(bd, cn)),
          Equal.cong(Pos, Z, t => Z.mul_pos(t, cn), Pos.mul(ad, Pos.mul(cd, bd)), Pos.mul(bd, Pos.mul(cd, ad)),
            Equal.trans(Pos, Pos.mul(ad, Pos.mul(cd, bd)), Pos.mul(Pos.mul(ad, cd), bd), Pos.mul(bd, Pos.mul(cd, ad)),
              Equal.sym(Pos, Pos.mul(Pos.mul(ad, cd), bd), Pos.mul(ad, Pos.mul(cd, bd)), Pos.mul_assoc(ad, cd, bd)),
              Equal.trans(Pos, Pos.mul(Pos.mul(ad, cd), bd), Pos.mul(Pos.mul(cd, ad), bd), Pos.mul(bd, Pos.mul(cd, ad)),
                Equal.cong(Pos, Pos, t => Pos.mul(t, bd), Pos.mul(ad, cd), Pos.mul(cd, ad), Pos.mul_comm(ad, cd)),
                Pos.mul_comm(Pos.mul(cd, ad), bd)))),
          Equal.sym(Z, Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(bd, cn)), Z.mul_pos(Pos.mul(bd, Pos.mul(cd, ad)), cn), Z.mul_pos_assoc(bd, Pos.mul(cd, ad), cn))))
      h2 = Z.le_rw(
        Z.add(Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(ad, cn)), Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(cd, an))),
        Z.add(Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(bd, cn)), Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(cd, an))),
        Z.add(Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(bd, cn)), Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(cd, bn))),
        Z.add(Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(bd, cn)), Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(cd, bn))),
        Equal.cong(Z, Z, t => Z.add(t, Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(cd, an))), Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(ad, cn)), Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(bd, cn)), eC),
        {==}, h1)
      h3 = Z.le_add_cancel_left(Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(cd, an)), Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(cd, bn)), Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(bd, cn)), h2)
      +cc = Pos.mul(cd, cd)
      eA = Equal.trans(Z,
        Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(cd, an)),
        Z.mul_pos(Pos.mul(cd, Pos.mul(cd, bd)), an),
        Z.mul_pos(cc, Z.mul_pos(bd, an)),
        Z.mul_pos_assoc(cd, Pos.mul(cd, bd), an),
        Equal.trans(Z,
          Z.mul_pos(Pos.mul(cd, Pos.mul(cd, bd)), an),
          Z.mul_pos(Pos.mul(bd, cc), an),
          Z.mul_pos(cc, Z.mul_pos(bd, an)),
          Equal.cong(Pos, Z, t => Z.mul_pos(t, an), Pos.mul(cd, Pos.mul(cd, bd)), Pos.mul(bd, cc),
            Equal.trans(Pos, Pos.mul(cd, Pos.mul(cd, bd)), Pos.mul(cc, bd), Pos.mul(bd, cc),
              Equal.sym(Pos, Pos.mul(cc, bd), Pos.mul(cd, Pos.mul(cd, bd)), Pos.mul_assoc(cd, cd, bd)),
              Pos.mul_comm(cc, bd))),
          Equal.sym(Z, Z.mul_pos(cc, Z.mul_pos(bd, an)), Z.mul_pos(Pos.mul(bd, cc), an), Z.mul_pos_assoc(bd, cc, an))))
      eB = Equal.trans(Z,
        Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(cd, bn)),
        Z.mul_pos(Pos.mul(cd, Pos.mul(cd, ad)), bn),
        Z.mul_pos(cc, Z.mul_pos(ad, bn)),
        Z.mul_pos_assoc(cd, Pos.mul(cd, ad), bn),
        Equal.trans(Z,
          Z.mul_pos(Pos.mul(cd, Pos.mul(cd, ad)), bn),
          Z.mul_pos(Pos.mul(ad, cc), bn),
          Z.mul_pos(cc, Z.mul_pos(ad, bn)),
          Equal.cong(Pos, Z, t => Z.mul_pos(t, bn), Pos.mul(cd, Pos.mul(cd, ad)), Pos.mul(ad, cc),
            Equal.trans(Pos, Pos.mul(cd, Pos.mul(cd, ad)), Pos.mul(cc, ad), Pos.mul(ad, cc),
              Equal.sym(Pos, Pos.mul(cc, ad), Pos.mul(cd, Pos.mul(cd, ad)), Pos.mul_assoc(cd, cd, ad)),
              Pos.mul_comm(cc, ad))),
          Equal.sym(Z, Z.mul_pos(cc, Z.mul_pos(ad, bn)), Z.mul_pos(Pos.mul(ad, cc), bn), Z.mul_pos_assoc(ad, cc, bn))))
      Z.le_mul_pos_cancel(cc, Z.mul_pos(bd, an), Z.mul_pos(ad, bn),
        Z.le_rw(Z.mul_pos(Pos.mul(cd, bd), Z.mul_pos(cd, an)), Z.mul_pos(cc, Z.mul_pos(bd, an)), Z.mul_pos(Pos.mul(cd, ad), Z.mul_pos(cd, bn)), Z.mul_pos(cc, Z.mul_pos(ad, bn)), eA, eB, h3))

def Q.le_mul_nonneg(+a: Q, +b: Q, +c: Q, hab: Q.le(a, b), hc: Q.nonneg(c)) -> Q.le(Q.mul(a, c), Q.mul(b, c)):
  match a b c hab hc:
    case Q{an, ad} Q{bn, bd} Q{Z{cp, cn}, cd} hab hc:
      hcZ = BNat.le_rw(
        BNat.add(BZ{}, BNat.mul(cn, BP{P1{}})), BNat.add(BZ{}, cn),
        BNat.add(BNat.mul(cp, BP{P1{}}), BZ{}), BNat.add(cp, BZ{}),
        Equal.cong(BNat, BNat, t => BNat.add(BZ{}, t), BNat.mul(cn, BP{P1{}}), cn, BNat.mul_one_r(cn)),
        Equal.cong(BNat, BNat, t => BNat.add(t, BZ{}), BNat.mul(cp, BP{P1{}}), cp, BNat.mul_one_r(cp)),
        hc)
      hZ2 = Z.le_mul_pos(cd, Z.mul(Z.mul_pos(bd, an), Z{cp, cn}), Z.mul(Z.mul_pos(ad, bn), Z{cp, cn}),
        Z.le_mul_nonneg(Z.mul_pos(bd, an), Z.mul_pos(ad, bn), Z{cp, cn}, hab, hcZ))
      hL = Equal.trans(Z,
        Z.mul_pos(cd, Z.mul(Z.mul_pos(bd, an), Z{cp, cn})),
        Z.mul_pos(cd, Z.mul_pos(bd, Z.mul(an, Z{cp, cn}))),
        Z.mul_pos(Pos.mul(bd, cd), Z.mul(an, Z{cp, cn})),
        Equal.cong(Z, Z, t => Z.mul_pos(cd, t), Z.mul(Z.mul_pos(bd, an), Z{cp, cn}), Z.mul_pos(bd, Z.mul(an, Z{cp, cn})), Equal.sym(Z, Z.mul_pos(bd, Z.mul(an, Z{cp, cn})), Z.mul(Z.mul_pos(bd, an), Z{cp, cn}), Z.mul_pos_mul(bd, an, Z{cp, cn}))),
        Z.mul_pos_assoc(bd, cd, Z.mul(an, Z{cp, cn})))
      hR = Equal.trans(Z,
        Z.mul_pos(cd, Z.mul(Z.mul_pos(ad, bn), Z{cp, cn})),
        Z.mul_pos(cd, Z.mul_pos(ad, Z.mul(bn, Z{cp, cn}))),
        Z.mul_pos(Pos.mul(ad, cd), Z.mul(bn, Z{cp, cn})),
        Equal.cong(Z, Z, t => Z.mul_pos(cd, t), Z.mul(Z.mul_pos(ad, bn), Z{cp, cn}), Z.mul_pos(ad, Z.mul(bn, Z{cp, cn})), Equal.sym(Z, Z.mul_pos(ad, Z.mul(bn, Z{cp, cn})), Z.mul(Z.mul_pos(ad, bn), Z{cp, cn}), Z.mul_pos_mul(ad, bn, Z{cp, cn}))),
        Z.mul_pos_assoc(ad, cd, Z.mul(bn, Z{cp, cn})))
      Z.le_rw(
        Z.mul_pos(cd, Z.mul(Z.mul_pos(bd, an), Z{cp, cn})), Z.mul_pos(Pos.mul(bd, cd), Z.mul(an, Z{cp, cn})),
        Z.mul_pos(cd, Z.mul(Z.mul_pos(ad, bn), Z{cp, cn})), Z.mul_pos(Pos.mul(ad, cd), Z.mul(bn, Z{cp, cn})),
        hL, hR, hZ2)

def Q.mul_comm(+a: Q, +b: Q) -> Q.eq(Q.mul(a, b), Q.mul(b, a)):
  match a b:
    case Q{an, ad} Q{bn, bd}:
      eD = Pos.mul_comm(bd, ad)
      hZ = Z.eq_mul_pos(Pos.mul(bd, ad), Z.mul(an, bn), Z.mul(bn, an), Z.mul_comm(an, bn))
      Z.eq_rw(
        Z.mul_pos(Pos.mul(bd, ad), Z.mul(an, bn)), Z.mul_pos(Pos.mul(bd, ad), Z.mul(an, bn)),
        Z.mul_pos(Pos.mul(bd, ad), Z.mul(bn, an)), Z.mul_pos(Pos.mul(ad, bd), Z.mul(bn, an)),
        {==}, Equal.cong(Pos, Z, t => Z.mul_pos(t, Z.mul(bn, an)), Pos.mul(bd, ad), Pos.mul(ad, bd), eD),
        hZ)

def BNat.succ_as_bp(k: BNat) -> PEx<&2, &2, Pos, p => {BNat.succ(k) == BP{p} : BNat}>:
  match k:
    case BZ{}:
      ExIntro{P1{}, {==}}
    case BP{p}:
      ExIntro{Pos.succ(p), {==}}

def Q.pos_diff.go(+dn: BNat, +dp: BNat, +k: BNat, ek: {BNat.add(BNat.succ(dn), k) == dp : BNat}, w: PEx<&2, &2, Pos, p => {BNat.succ(k) == BP{p} : BNat}>) -> PEx<&2, &2, Pos, p => {BNat.add(dn, BP{p}) == dp : BNat}>:
  ExIntro{+p, ep} = w
  s1 = Equal.cong(BNat, BNat, t => BNat.add(dn, t), BP{p}, BNat.succ(k), Equal.sym(BNat, BNat.succ(k), BP{p}, ep))
  s2 = BNat.add_succ_r(dn, k)
  s3 = Equal.sym(BNat, BNat.add(BNat.succ(dn), k), BNat.succ(BNat.add(dn, k)), BNat.add_succ_l(dn, k))
  ExIntro{p, Equal.trans(BNat, BNat.add(dn, BP{p}), BNat.add(dn, BNat.succ(k)), dp, s1, Equal.trans(BNat, BNat.add(dn, BNat.succ(k)), BNat.succ(BNat.add(dn, k)), dp, s2, Equal.trans(BNat, BNat.succ(BNat.add(dn, k)), BNat.add(BNat.succ(dn), k), dp, s3, ek)))}

def Q.pos_diff.unpack(+dn: BNat, +dp: BNat, hdN: BNat.lt(dn, dp)) -> PEx<&2, &2, Pos, p => {BNat.add(dn, BP{p}) == dp : BNat}>:
  ExIntro{+k, ek} = hdN
  Q.pos_diff.go(dn, dp, k, ek, BNat.succ_as_bp(k))

def Q.pos_diff(+d: Q, hd: Q.pos(d)) -> PEx<&2, &2, Pos, p => {BNat.add(Z.n(Q.num(d)), BP{p}) == Z.p(Q.num(d)) : BNat}>:
  match d hd:
    case Q{Z{dp, dn}, dd} hd:
      hdN = BNat.lt_rw(
        BNat.add(BZ{}, BNat.mul(dn, BP{P1{}})), dn,
        BNat.add(BNat.mul(dp, BP{P1{}}), BZ{}), dp,
        BNat.mul_one_r(dn),
        Equal.trans(BNat, BNat.add(BNat.mul(dp, BP{P1{}}), BZ{}), BNat.mul(dp, BP{P1{}}), dp, BNat.add_zero_r(BNat.mul(dp, BP{P1{}})), BNat.mul_one_r(dp)),
        hd)
      Q.pos_diff.unpack(dn, dp, hdN)

def Q.cancel_pos_right(+x: Q, +d: Q, +dPos: Pos, +eDiff: {BNat.add(Z.n(Q.num(d)), BP{dPos}) == Z.p(Q.num(d)) : BNat}) -> Q.eq(Q.mul(Q.mul(x, d), Q{Z.of_pos(Q.den(d)), dPos}), x):
  match x d eDiff:
    case Q{Z{xp, xn}, xd} Q{Z{dp, dn}, dd} eDiff:
      e1 = Equal.trans(BNat, BNat.mul(xp, dp), BNat.mul(xp, BNat.add(dn, BP{dPos})), BNat.add(BNat.mul(xp, dn), BNat.mul(xp, BP{dPos})),
        Equal.cong(BNat, BNat, t => BNat.mul(xp, t), dp, BNat.add(dn, BP{dPos}), Equal.sym(BNat, BNat.add(dn, BP{dPos}), dp, eDiff)),
        BNat.mul_add_r(xp, dn, BP{dPos}))
      e2 = Equal.trans(BNat, BNat.mul(xn, dp), BNat.mul(xn, BNat.add(dn, BP{dPos})), BNat.add(BNat.mul(xn, dn), BNat.mul(xn, BP{dPos})),
        Equal.cong(BNat, BNat, t => BNat.mul(xn, t), dp, BNat.add(dn, BP{dPos}), Equal.sym(BNat, BNat.add(dn, BP{dPos}), dp, eDiff)),
        BNat.mul_add_r(xn, dn, BP{dPos}))
      +C = BNat.add(BNat.mul(xp, dn), BNat.mul(xn, dn))
      hL = Equal.trans(BNat,
        BNat.add(BNat.add(BNat.mul(xp, dp), BNat.mul(xn, dn)), BNat.mul(xn, BP{dPos})),
        BNat.add(BNat.add(BNat.add(BNat.mul(xp, dn), BNat.mul(xp, BP{dPos})), BNat.mul(xn, dn)), BNat.mul(xn, BP{dPos})),
        BNat.add(C, BNat.add(BNat.mul(xp, BP{dPos}), BNat.mul(xn, BP{dPos}))),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.add(t, BNat.mul(xn, dn)), BNat.mul(xn, BP{dPos})), BNat.mul(xp, dp), BNat.add(BNat.mul(xp, dn), BNat.mul(xp, BP{dPos})), e1),
        Equal.trans(BNat,
          BNat.add(BNat.add(BNat.add(BNat.mul(xp, dn), BNat.mul(xp, BP{dPos})), BNat.mul(xn, dn)), BNat.mul(xn, BP{dPos})),
          BNat.add(BNat.add(C, BNat.mul(xp, BP{dPos})), BNat.mul(xn, BP{dPos})),
          BNat.add(C, BNat.add(BNat.mul(xp, BP{dPos}), BNat.mul(xn, BP{dPos}))),
          Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(xn, BP{dPos})),
            BNat.add(BNat.add(BNat.mul(xp, dn), BNat.mul(xp, BP{dPos})), BNat.mul(xn, dn)),
            BNat.add(C, BNat.mul(xp, BP{dPos})),
            Equal.trans(BNat,
              BNat.add(BNat.add(BNat.mul(xp, dn), BNat.mul(xp, BP{dPos})), BNat.mul(xn, dn)),
              BNat.add(BNat.mul(xp, dn), BNat.add(BNat.mul(xp, BP{dPos}), BNat.mul(xn, dn))),
              BNat.add(C, BNat.mul(xp, BP{dPos})),
              BNat.add_assoc(BNat.mul(xp, dn), BNat.mul(xp, BP{dPos}), BNat.mul(xn, dn)),
              Equal.trans(BNat,
                BNat.add(BNat.mul(xp, dn), BNat.add(BNat.mul(xp, BP{dPos}), BNat.mul(xn, dn))),
                BNat.add(BNat.mul(xp, dn), BNat.add(BNat.mul(xn, dn), BNat.mul(xp, BP{dPos}))),
                BNat.add(C, BNat.mul(xp, BP{dPos})),
                Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(xp, dn), t), BNat.add(BNat.mul(xp, BP{dPos}), BNat.mul(xn, dn)), BNat.add(BNat.mul(xn, dn), BNat.mul(xp, BP{dPos})), BNat.add_comm(BNat.mul(xp, BP{dPos}), BNat.mul(xn, dn))),
                Equal.sym(BNat, BNat.add(C, BNat.mul(xp, BP{dPos})), BNat.add(BNat.mul(xp, dn), BNat.add(BNat.mul(xn, dn), BNat.mul(xp, BP{dPos}))), BNat.add_assoc(BNat.mul(xp, dn), BNat.mul(xn, dn), BNat.mul(xp, BP{dPos})))))),
          BNat.add_assoc(C, BNat.mul(xp, BP{dPos}), BNat.mul(xn, BP{dPos}))))
      hR = Equal.trans(BNat,
        BNat.add(BNat.mul(xp, BP{dPos}), BNat.add(BNat.mul(xp, dn), BNat.mul(xn, dp))),
        BNat.add(BNat.mul(xp, BP{dPos}), BNat.add(C, BNat.mul(xn, BP{dPos}))),
        BNat.add(C, BNat.add(BNat.mul(xp, BP{dPos}), BNat.mul(xn, BP{dPos}))),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(xp, BP{dPos}), t), BNat.add(BNat.mul(xp, dn), BNat.mul(xn, dp)), BNat.add(C, BNat.mul(xn, BP{dPos})),
          Equal.trans(BNat, BNat.add(BNat.mul(xp, dn), BNat.mul(xn, dp)), BNat.add(BNat.mul(xp, dn), BNat.add(BNat.mul(xn, dn), BNat.mul(xn, BP{dPos}))), BNat.add(C, BNat.mul(xn, BP{dPos})),
            Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(xp, dn), t), BNat.mul(xn, dp), BNat.add(BNat.mul(xn, dn), BNat.mul(xn, BP{dPos})), e2),
            Equal.sym(BNat, BNat.add(C, BNat.mul(xn, BP{dPos})), BNat.add(BNat.mul(xp, dn), BNat.add(BNat.mul(xn, dn), BNat.mul(xn, BP{dPos}))), BNat.add_assoc(BNat.mul(xp, dn), BNat.mul(xn, dn), BNat.mul(xn, BP{dPos}))))),
        Equal.trans(BNat,
          BNat.add(BNat.mul(xp, BP{dPos}), BNat.add(C, BNat.mul(xn, BP{dPos}))),
          BNat.add(BNat.add(BNat.mul(xp, BP{dPos}), C), BNat.mul(xn, BP{dPos})),
          BNat.add(C, BNat.add(BNat.mul(xp, BP{dPos}), BNat.mul(xn, BP{dPos}))),
          Equal.sym(BNat, BNat.add(BNat.add(BNat.mul(xp, BP{dPos}), C), BNat.mul(xn, BP{dPos})), BNat.add(BNat.mul(xp, BP{dPos}), BNat.add(C, BNat.mul(xn, BP{dPos}))), BNat.add_assoc(BNat.mul(xp, BP{dPos}), C, BNat.mul(xn, BP{dPos}))),
          Equal.trans(BNat,
            BNat.add(BNat.add(BNat.mul(xp, BP{dPos}), C), BNat.mul(xn, BP{dPos})),
            BNat.add(BNat.add(C, BNat.mul(xp, BP{dPos})), BNat.mul(xn, BP{dPos})),
            BNat.add(C, BNat.add(BNat.mul(xp, BP{dPos}), BNat.mul(xn, BP{dPos}))),
            Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(xn, BP{dPos})), BNat.add(BNat.mul(xp, BP{dPos}), C), BNat.add(C, BNat.mul(xp, BP{dPos})), BNat.add_comm(BNat.mul(xp, BP{dPos}), C)),
            BNat.add_assoc(C, BNat.mul(xp, BP{dPos}), BNat.mul(xn, BP{dPos})))))
      hZD = Equal.trans(BNat,
        BNat.add(BNat.add(BNat.mul(xp, dp), BNat.mul(xn, dn)), BNat.mul(xn, BP{dPos})),
        BNat.add(C, BNat.add(BNat.mul(xp, BP{dPos}), BNat.mul(xn, BP{dPos}))),
        BNat.add(BNat.mul(xp, BP{dPos}), BNat.add(BNat.mul(xp, dn), BNat.mul(xn, dp))),
        hL, Equal.sym(BNat, BNat.add(BNat.mul(xp, BP{dPos}), BNat.add(BNat.mul(xp, dn), BNat.mul(xn, dp))), BNat.add(C, BNat.add(BNat.mul(xp, BP{dPos}), BNat.mul(xn, BP{dPos}))), hR))
      step0 = Z.eq_mul_pos(xd, Z.mul_pos(dd, Z.mul(Z{xp, xn}, Z{dp, dn})), Z.mul_pos(dd, Z.mul_pos(dPos, Z{xp, xn})),
        Z.eq_mul_pos(dd, Z.mul(Z{xp, xn}, Z{dp, dn}), Z.mul_pos(dPos, Z{xp, xn}), hZD))
      eProd = Equal.trans(Z,
        Z.mul_pos(xd, Z.mul_pos(dd, Z.mul_pos(dPos, Z{xp, xn}))),
        Z.mul_pos(xd, Z.mul_pos(Pos.mul(dPos, dd), Z{xp, xn})),
        Z.mul_pos(Pos.mul(Pos.mul(xd, dd), dPos), Z{xp, xn}),
        Equal.cong(Z, Z, t => Z.mul_pos(xd, t), Z.mul_pos(dd, Z.mul_pos(dPos, Z{xp, xn})), Z.mul_pos(Pos.mul(dPos, dd), Z{xp, xn}), Z.mul_pos_assoc(dPos, dd, Z{xp, xn})),
        Equal.trans(Z,
          Z.mul_pos(xd, Z.mul_pos(Pos.mul(dPos, dd), Z{xp, xn})),
          Z.mul_pos(Pos.mul(Pos.mul(dPos, dd), xd), Z{xp, xn}),
          Z.mul_pos(Pos.mul(Pos.mul(xd, dd), dPos), Z{xp, xn}),
          Z.mul_pos_assoc(Pos.mul(dPos, dd), xd, Z{xp, xn}),
          Equal.cong(Pos, Z, t => Z.mul_pos(t, Z{xp, xn}), Pos.mul(Pos.mul(dPos, dd), xd), Pos.mul(Pos.mul(xd, dd), dPos),
            Equal.trans(Pos, Pos.mul(Pos.mul(dPos, dd), xd), Pos.mul(xd, Pos.mul(dPos, dd)), Pos.mul(Pos.mul(xd, dd), dPos),
              Pos.mul_comm(Pos.mul(dPos, dd), xd),
              Equal.trans(Pos, Pos.mul(xd, Pos.mul(dPos, dd)), Pos.mul(xd, Pos.mul(dd, dPos)), Pos.mul(Pos.mul(xd, dd), dPos),
                Equal.cong(Pos, Pos, t => Pos.mul(xd, t), Pos.mul(dPos, dd), Pos.mul(dd, dPos), Pos.mul_comm(dPos, dd)),
                Equal.sym(Pos, Pos.mul(Pos.mul(xd, dd), dPos), Pos.mul(xd, Pos.mul(dd, dPos)), Pos.mul_assoc(xd, dd, dPos)))))))
      eLeft = Equal.cong(Z, Z, t => Z.mul_pos(xd, t), Z.mul_pos(dd, Z.mul(Z{xp, xn}, Z{dp, dn})), Z.mul(Z.mul(Z{xp, xn}, Z{dp, dn}), Z.of_pos(dd)),
        Equal.sym(Z, Z.mul(Z.mul(Z{xp, xn}, Z{dp, dn}), Z.of_pos(dd)), Z.mul_pos(dd, Z.mul(Z{xp, xn}, Z{dp, dn})), Z.mul_of_pos(Z.mul(Z{xp, xn}, Z{dp, dn}), dd)))
      Z.eq_rw(
        Z.mul_pos(xd, Z.mul_pos(dd, Z.mul(Z{xp, xn}, Z{dp, dn}))),
        Z.mul_pos(xd, Z.mul(Z.mul(Z{xp, xn}, Z{dp, dn}), Z.of_pos(dd))),
        Z.mul_pos(xd, Z.mul_pos(dd, Z.mul_pos(dPos, Z{xp, xn}))),
        Z.mul_pos(Pos.mul(Pos.mul(xd, dd), dPos), Z{xp, xn}),
        eLeft, eProd, step0)

def Q.nonneg_of_bnat(+k: BNat, +d: Pos) -> Q.nonneg(Q{Z.of_bnat(k), d}):
  ExIntro{BNat.mul(k, BP{P1{}}), Equal.sym(BNat, BNat.add(BNat.mul(k, BP{P1{}}), BZ{}), BNat.mul(k, BP{P1{}}), BNat.add_zero_r(BNat.mul(k, BP{P1{}})))}

def Q.le_mul_pos_cancel_left.go(+d: Q, +a: Q, +b: Q, h: Q.le(Q.mul(d, a), Q.mul(d, b)), w: PEx<&2, &2, Pos, p => {BNat.add(Z.n(Q.num(d)), BP{p}) == Z.p(Q.num(d)) : BNat}>) -> Q.le(a, b):
  ExIntro{+dPos, +eDiff} = w
  +dInv = {Q{Z.of_pos(Q.den(d)), dPos} : Q}
  dInvNonneg = Q.nonneg_of_bnat(BP{Q.den(d)}, dPos)
  hSwap = Q.le_trans(Q.mul(a, d), Q.mul(d, a), Q.mul(b, d),
    Q.le_of_eq(Q.mul(a, d), Q.mul(d, a), Q.mul_comm(a, d)),
    Q.le_trans(Q.mul(d, a), Q.mul(d, b), Q.mul(b, d), h, Q.le_of_eq(Q.mul(d, b), Q.mul(b, d), Q.mul_comm(d, b))))
  hMul = Q.le_mul_nonneg(Q.mul(a, d), Q.mul(b, d), dInv, hSwap, dInvNonneg)
  cA = Q.cancel_pos_right(a, d, dPos, eDiff)
  cB = Q.cancel_pos_right(b, d, dPos, eDiff)
  Q.le_trans(a, Q.mul(Q.mul(a, d), dInv), b,
    Q.le_of_eq(a, Q.mul(Q.mul(a, d), dInv), Q.eq_sym(Q.mul(Q.mul(a, d), dInv), a, cA)),
    Q.le_trans(Q.mul(Q.mul(a, d), dInv), Q.mul(Q.mul(b, d), dInv), b, hMul, Q.le_of_eq(Q.mul(Q.mul(b, d), dInv), b, cB)))

def Q.le_mul_pos_cancel_left(+d: Q, +a: Q, +b: Q, hd: Q.pos(d), h: Q.le(Q.mul(d, a), Q.mul(d, b))) -> Q.le(a, b):
  Q.le_mul_pos_cancel_left.go(d, a, b, h, Q.pos_diff(d, hd))

def Q.add_comm(+a: Q, +b: Q) -> Q.eq(Q.add(a, b), Q.add(b, a)):
  match a b:
    case Q{Z{ap, an}, ad} Q{Z{bp, bn}, bd}:
      eD = Pos.mul_comm(bd, ad)
      eZ = Equal.trans(BNat,
        BNat.add(BNat.add(BNat.mul(ap, BP{bd}), BNat.mul(bp, BP{ad})), BNat.add(BNat.mul(bn, BP{ad}), BNat.mul(an, BP{bd}))),
        BNat.add(BNat.add(BNat.mul(bp, BP{ad}), BNat.mul(ap, BP{bd})), BNat.add(BNat.mul(bn, BP{ad}), BNat.mul(an, BP{bd}))),
        BNat.add(BNat.add(BNat.mul(bp, BP{ad}), BNat.mul(ap, BP{bd})), BNat.add(BNat.mul(an, BP{bd}), BNat.mul(bn, BP{ad}))),
        Equal.cong(BNat, BNat, t => BNat.add(t, BNat.add(BNat.mul(bn, BP{ad}), BNat.mul(an, BP{bd}))), BNat.add(BNat.mul(ap, BP{bd}), BNat.mul(bp, BP{ad})), BNat.add(BNat.mul(bp, BP{ad}), BNat.mul(ap, BP{bd})), BNat.add_comm(BNat.mul(ap, BP{bd}), BNat.mul(bp, BP{ad}))),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.add(BNat.mul(bp, BP{ad}), BNat.mul(ap, BP{bd})), t), BNat.add(BNat.mul(bn, BP{ad}), BNat.mul(an, BP{bd})), BNat.add(BNat.mul(an, BP{bd}), BNat.mul(bn, BP{ad})), BNat.add_comm(BNat.mul(bn, BP{ad}), BNat.mul(an, BP{bd}))))
      +nAB = {Z{BNat.add(BNat.mul(ap, BP{bd}), BNat.mul(bp, BP{ad})), BNat.add(BNat.mul(an, BP{bd}), BNat.mul(bn, BP{ad}))} : Z}
      +nBA = {Z{BNat.add(BNat.mul(bp, BP{ad}), BNat.mul(ap, BP{bd})), BNat.add(BNat.mul(bn, BP{ad}), BNat.mul(an, BP{bd}))} : Z}
      Z.eq_rw(
        Z.mul_pos(Pos.mul(bd, ad), nAB), Z.mul_pos(Pos.mul(bd, ad), nAB),
        Z.mul_pos(Pos.mul(bd, ad), nBA), Z.mul_pos(Pos.mul(ad, bd), nBA),
        {==}, Equal.cong(Pos, Z, t => Z.mul_pos(t, nBA), Pos.mul(bd, ad), Pos.mul(ad, bd), eD),
        Z.eq_mul_pos(Pos.mul(bd, ad), nAB, nBA, eZ))

def Q.add_assoc.aux(+ap: BNat, +bp: BNat, +cp: BNat, +dA: Pos, +dB: Pos, +dC: Pos) -> {BNat.add(BNat.mul(BNat.add(BNat.mul(ap, BP{dB}), BNat.mul(bp, BP{dA})), BP{dC}), BNat.mul(cp, BP{Pos.mul(dA, dB)})) == BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})) : BNat}:
  %Equal.sym(BNat, BNat.mul(BNat.add(BNat.mul(ap, BP{dB}), BNat.mul(bp, BP{dA})), BP{dC}), BNat.add(BNat.mul(BNat.mul(ap, BP{dB}), BP{dC}), BNat.mul(BNat.mul(bp, BP{dA}), BP{dC})), BNat.mul_add_l(BNat.mul(ap, BP{dB}), BNat.mul(bp, BP{dA}), BP{dC})) : {BNat.add(_, BNat.mul(cp, BP{Pos.mul(dA, dB)})) == BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})) : BNat}
  %Equal.sym(BNat, BNat.add(BNat.add(BNat.mul(BNat.mul(ap, BP{dB}), BP{dC}), BNat.mul(BNat.mul(bp, BP{dA}), BP{dC})), BNat.mul(cp, BP{Pos.mul(dA, dB)})), BNat.add(BNat.mul(BNat.mul(ap, BP{dB}), BP{dC}), BNat.add(BNat.mul(BNat.mul(bp, BP{dA}), BP{dC}), BNat.mul(cp, BP{Pos.mul(dA, dB)}))), BNat.add_assoc(BNat.mul(BNat.mul(ap, BP{dB}), BP{dC}), BNat.mul(BNat.mul(bp, BP{dA}), BP{dC}), BNat.mul(cp, BP{Pos.mul(dA, dB)}))) : {_ == BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.mul(ap, BP{dB}), BP{dC}), BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul_assoc(ap, BP{dB}, BP{dC})) : {BNat.add(_, BNat.add(BNat.mul(BNat.mul(bp, BP{dA}), BP{dC}), BNat.mul(cp, BP{Pos.mul(dA, dB)}))) == BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})) : BNat}
  %Equal.sym(BNat, BNat.mul(BNat.mul(bp, BP{dA}), BP{dC}), BNat.mul(bp, BP{Pos.mul(dA, dC)}), BNat.mul_assoc(bp, BP{dA}, BP{dC})) : {BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.add(_, BNat.mul(cp, BP{Pos.mul(dA, dB)}))) == BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})) : BNat}
  %Equal.sym(Pos, Pos.mul(dA, dC), Pos.mul(dC, dA), Pos.mul_comm(dA, dC)) : {BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.add(BNat.mul(bp, BP{_}), BNat.mul(cp, BP{Pos.mul(dA, dB)}))) == BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})) : BNat}
  %BNat.mul_assoc(bp, BP{dC}, BP{dA}) : {BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.add(_, BNat.mul(cp, BP{Pos.mul(dA, dB)}))) == BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})) : BNat}
  %Equal.sym(Pos, Pos.mul(dA, dB), Pos.mul(dB, dA), Pos.mul_comm(dA, dB)) : {BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.add(BNat.mul(BNat.mul(bp, BP{dC}), BP{dA}), BNat.mul(cp, BP{_}))) == BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})) : BNat}
  %BNat.mul_assoc(cp, BP{dB}, BP{dA}) : {BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.add(BNat.mul(BNat.mul(bp, BP{dC}), BP{dA}), _)) == BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})) : BNat}
  %BNat.mul_add_l(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB}), BP{dA}) : {BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), _) == BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})) : BNat}
  {==}

def Q.add_assoc(+a: Q, +b: Q, +c: Q) -> Q.eq(Q.add(Q.add(a, b), c), Q.add(a, Q.add(b, c))):
  match a b c:
    case Q{Z{ap, an}, dA} Q{Z{bp, bn}, dB} Q{Z{cp, cn}, dC}:
      eD = Pos.mul_assoc(dA, dB, dC)
      eZ = Z.mk_cong(
        BNat.add(BNat.mul(BNat.add(BNat.mul(ap, BP{dB}), BNat.mul(bp, BP{dA})), BP{dC}), BNat.mul(cp, BP{Pos.mul(dA, dB)})),
        BNat.add(BNat.mul(ap, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bp, BP{dC}), BNat.mul(cp, BP{dB})), BP{dA})),
        BNat.add(BNat.mul(BNat.add(BNat.mul(an, BP{dB}), BNat.mul(bn, BP{dA})), BP{dC}), BNat.mul(cn, BP{Pos.mul(dA, dB)})),
        BNat.add(BNat.mul(an, BP{Pos.mul(dB, dC)}), BNat.mul(BNat.add(BNat.mul(bn, BP{dC}), BNat.mul(cn, BP{dB})), BP{dA})),
        Q.add_assoc.aux(ap, bp, cp, dA, dB, dC),
        Q.add_assoc.aux(an, bn, cn, dA, dB, dC))
      +numL = Q.num(Q.add(Q.add(Q{Z{ap, an}, dA}, Q{Z{bp, bn}, dB}), Q{Z{cp, cn}, dC}))
      +numR = Q.num(Q.add(Q{Z{ap, an}, dA}, Q.add(Q{Z{bp, bn}, dB}, Q{Z{cp, cn}, dC})))
      Z.eq_rw(
        Z.mul_pos(Pos.mul(Pos.mul(dA, dB), dC), numL), Z.mul_pos(Pos.mul(dA, Pos.mul(dB, dC)), numL),
        Z.mul_pos(Pos.mul(Pos.mul(dA, dB), dC), numL), Z.mul_pos(Pos.mul(Pos.mul(dA, dB), dC), numR),
        Equal.cong(Pos, Z, t => Z.mul_pos(t, numL), Pos.mul(Pos.mul(dA, dB), dC), Pos.mul(dA, Pos.mul(dB, dC)), eD),
        Equal.cong(Z, Z, t => Z.mul_pos(Pos.mul(Pos.mul(dA, dB), dC), t), numL, numR, eZ),
        Z.eq_refl(Z.mul_pos(Pos.mul(Pos.mul(dA, dB), dC), numL)))

def Q.add_congr(+a: Q, +a2: Q, +b: Q, +b2: Q, +ha: Q.eq(a, a2), +hb: Q.eq(b, b2)) -> Q.eq(Q.add(a, b), Q.add(a2, b2)):
  Q.le_antisymm(Q.add(a, b), Q.add(a2, b2),
    Q.le_add_le(a, a2, b, b2, Q.le_of_eq(a, a2, ha), Q.le_of_eq(b, b2, hb)),
    Q.le_add_le(a2, a, b2, b, Q.le_of_eq(a2, a, Q.eq_sym(a, a2, ha)), Q.le_of_eq(b2, b, Q.eq_sym(b, b2, hb))))

def Q.add_zero_r(+x: Q) -> Q.eq(Q.add(x, Q.zero()), x):
  match x:
    case Q{Z{xp, xn}, xd}:
      eD = Equal.sym(Pos, Pos.mul(xd, P1{}), xd, Pos.mul_one_r(xd))
      eP = Equal.trans(BNat, BNat.add(BNat.mul(xp, BP{P1{}}), BZ{}), BNat.mul(xp, BP{P1{}}), xp, BNat.add_zero_r(BNat.mul(xp, BP{P1{}})), BNat.mul_one_r(xp))
      eN = Equal.trans(BNat, BNat.add(BNat.mul(xn, BP{P1{}}), BZ{}), BNat.mul(xn, BP{P1{}}), xn, BNat.add_zero_r(BNat.mul(xn, BP{P1{}})), BNat.mul_one_r(xn))
      eZ = Z.mk_cong(BNat.add(BNat.mul(xp, BP{P1{}}), BZ{}), xp, BNat.add(BNat.mul(xn, BP{P1{}}), BZ{}), xn, eP, eN)
      Z.eq_rw(
        Z.mul_pos(xd, Z{xp, xn}), Z.mul_pos(xd, Z{BNat.add(BNat.mul(xp, BP{P1{}}), BZ{}), BNat.add(BNat.mul(xn, BP{P1{}}), BZ{})}),
        Z.mul_pos(xd, Z{xp, xn}), Z.mul_pos(Pos.mul(xd, P1{}), Z{xp, xn}),
        Equal.cong(Z, Z, t => Z.mul_pos(xd, t), Z{xp, xn}, Z{BNat.add(BNat.mul(xp, BP{P1{}}), BZ{}), BNat.add(BNat.mul(xn, BP{P1{}}), BZ{})}, Equal.sym(Z, Z{BNat.add(BNat.mul(xp, BP{P1{}}), BZ{}), BNat.add(BNat.mul(xn, BP{P1{}}), BZ{})}, Z{xp, xn}, eZ)),
        Equal.cong(Pos, Z, t => Z.mul_pos(t, Z{xp, xn}), xd, Pos.mul(xd, P1{}), eD),
        Z.eq_refl(Z.mul_pos(xd, Z{xp, xn})))

def Q.add_zero_l(+x: Q) -> Q.eq(Q.add(Q.zero(), x), x):
  Q.eq_trans(Q.add(Q.zero(), x), Q.add(x, Q.zero()), x, Q.add_comm(Q.zero(), x), Q.add_zero_r(x))

def Q.neg_le_neg(+a: Q, +b: Q, h: Q.le(a, b)) -> Q.le(Q.neg(b), Q.neg(a)):
  match a b h:
    case Q{Z{ap, an}, ad} Q{Z{bp, bn}, bd} h:
      BNat.le_rw(
        BNat.add(BNat.mul(ap, BP{bd}), BNat.mul(bn, BP{ad})),
        BNat.add(BNat.mul(bn, BP{ad}), BNat.mul(ap, BP{bd})),
        BNat.add(BNat.mul(bp, BP{ad}), BNat.mul(an, BP{bd})),
        BNat.add(BNat.mul(an, BP{bd}), BNat.mul(bp, BP{ad})),
        BNat.add_comm(BNat.mul(ap, BP{bd}), BNat.mul(bn, BP{ad})),
        BNat.add_comm(BNat.mul(bp, BP{ad}), BNat.mul(an, BP{bd})),
        h)

def Q.neg_congr(+a: Q, +b: Q, +h: Q.eq(a, b)) -> Q.eq(Q.neg(a), Q.neg(b)):
  Q.le_antisymm(Q.neg(a), Q.neg(b),
    Q.neg_le_neg(b, a, Q.le_of_eq(b, a, Q.eq_sym(a, b, h))),
    Q.neg_le_neg(a, b, Q.le_of_eq(a, b, h)))

def Q.sub_congr(+a: Q, +a2: Q, +b: Q, +b2: Q, ha: Q.eq(a, a2), hb: Q.eq(b, b2)) -> Q.eq(Q.sub(a, b), Q.sub(a2, b2)):
  Q.add_congr(a, a2, Q.neg(b), Q.neg(b2), ha, Q.neg_congr(b, b2, hb))

def Q.sub_le_sub(+a: Q, +b: Q, +c: Q, +d: Q, h1: Q.le(a, b), h2: Q.le(d, c)) -> Q.le(Q.sub(a, c), Q.sub(b, d)):
  Q.le_add_le(a, b, Q.neg(c), Q.neg(d), h1, Q.neg_le_neg(d, c, h2))

def Q.neg_add_self(+b: Q) -> Q.eq(Q.add(Q.neg(b), b), Q.zero()):
  match b:
    case Q{Z{bp, bn}, bd}:
      +p = BNat.mul(bp, BP{bd})
      +n = BNat.mul(bn, BP{bd})
      eL = Equal.trans(BNat,
        BNat.add(BNat.mul(BNat.add(n, p), BP{P1{}}), BZ{}),
        BNat.mul(BNat.add(n, p), BP{P1{}}),
        BNat.add(p, n),
        BNat.add_zero_r(BNat.mul(BNat.add(n, p), BP{P1{}})),
        Equal.trans(BNat, BNat.mul(BNat.add(n, p), BP{P1{}}), BNat.add(n, p), BNat.add(p, n), BNat.mul_one_r(BNat.add(n, p)), BNat.add_comm(n, p)))
      eR = Equal.sym(BNat, BNat.mul(BNat.add(p, n), BP{P1{}}), BNat.add(p, n), BNat.mul_one_r(BNat.add(p, n)))
      Equal.trans(BNat, BNat.add(BNat.mul(BNat.add(n, p), BP{P1{}}), BZ{}), BNat.add(p, n), BNat.mul(BNat.add(p, n), BP{P1{}}), eL, eR)

def Q.add_neg_self(+b: Q) -> Q.eq(Q.add(b, Q.neg(b)), Q.zero()):
  Q.eq_trans(Q.add(b, Q.neg(b)), Q.add(Q.neg(b), b), Q.zero(), Q.add_comm(b, Q.neg(b)), Q.neg_add_self(b))

def Q.neg_neg(+a: Q) -> Q.eq(Q.neg(Q.neg(a)), a):
  match a:
    case Q{Z{ap, an}, ad}:
      Q.eq_refl(Q{Z{ap, an}, ad})

def Q.neg_add(+a: Q, +b: Q) -> Q.eq(Q.neg(Q.add(a, b)), Q.add(Q.neg(a), Q.neg(b))):
  match a b:
    case Q{Z{ap, an}, ad} Q{Z{bp, bn}, bd}:
      Q.eq_refl(Q.neg(Q.add(Q{Z{ap, an}, ad}, Q{Z{bp, bn}, bd})))

def Q.add4(+a: Q, +b: Q, +c: Q, +d: Q) -> Q.eq(Q.add(Q.add(a, b), Q.add(c, d)), Q.add(Q.add(a, c), Q.add(b, d))):
  s2 = Q.eq_trans(Q.add(b, Q.add(c, d)), Q.add(Q.add(b, c), d), Q.add(c, Q.add(b, d)),
    Q.eq_sym(Q.add(Q.add(b, c), d), Q.add(b, Q.add(c, d)), Q.add_assoc(b, c, d)),
    Q.eq_trans(Q.add(Q.add(b, c), d), Q.add(Q.add(c, b), d), Q.add(c, Q.add(b, d)),
      Q.add_congr(Q.add(b, c), Q.add(c, b), d, d, Q.add_comm(b, c), Q.eq_refl(d)),
      Q.add_assoc(c, b, d)))
  Q.eq_trans(Q.add(Q.add(a, b), Q.add(c, d)), Q.add(a, Q.add(b, Q.add(c, d))), Q.add(Q.add(a, c), Q.add(b, d)),
    Q.add_assoc(a, b, Q.add(c, d)),
    Q.eq_trans(Q.add(a, Q.add(b, Q.add(c, d))), Q.add(a, Q.add(c, Q.add(b, d))), Q.add(Q.add(a, c), Q.add(b, d)),
      Q.add_congr(a, a, Q.add(b, Q.add(c, d)), Q.add(c, Q.add(b, d)), Q.eq_refl(a), s2),
      Q.eq_sym(Q.add(Q.add(a, c), Q.add(b, d)), Q.add(a, Q.add(c, Q.add(b, d))), Q.add_assoc(a, c, Q.add(b, d)))))

def Q.add_sub_cancel(+x: Q, +d: Q) -> Q.eq(Q.sub(Q.add(x, d), d), x):
  Q.eq_trans(Q.sub(Q.add(x, d), d), Q.add(x, Q.add(d, Q.neg(d))), x,
    Q.add_assoc(x, d, Q.neg(d)),
    Q.eq_trans(Q.add(x, Q.add(d, Q.neg(d))), Q.add(x, Q.zero()), x,
      Q.add_congr(x, x, Q.add(d, Q.neg(d)), Q.zero(), Q.eq_refl(x), Q.add_neg_self(d)),
      Q.add_zero_r(x)))

def Q.sub_add_cancel(+x: Q, +d: Q) -> Q.eq(Q.add(Q.sub(x, d), d), x):
  Q.eq_trans(Q.add(Q.sub(x, d), d), Q.add(x, Q.add(Q.neg(d), d)), x,
    Q.add_assoc(x, Q.neg(d), d),
    Q.eq_trans(Q.add(x, Q.add(Q.neg(d), d)), Q.add(x, Q.zero()), x,
      Q.add_congr(x, x, Q.add(Q.neg(d), d), Q.zero(), Q.eq_refl(x), Q.neg_add_self(d)),
      Q.add_zero_r(x)))

def Q.add_nonneg(+a: Q, +b: Q, ha: Q.nonneg(a), hb: Q.nonneg(b)) -> Q.nonneg(Q.add(a, b)):
  Q.le_trans(Q.zero(), Q.add(Q.zero(), Q.zero()), Q.add(a, b),
    Q.le_of_eq(Q.zero(), Q.add(Q.zero(), Q.zero()), Q.eq_sym(Q.add(Q.zero(), Q.zero()), Q.zero(), Q.add_zero_r(Q.zero()))),
    Q.le_add_le(Q.zero(), a, Q.zero(), b, ha, hb))

def Q.add_nonneg_eq_zero_left(+a: Q, +b: Q, ha: Q.nonneg(a), hb: Q.nonneg(b), hSum: Q.eq(Q.add(a, b), Q.zero())) -> Q.eq(a, Q.zero()):
  hLe = Q.le_trans(a, Q.add(a, Q.zero()), Q.zero(),
    Q.le_of_eq(a, Q.add(a, Q.zero()), Q.eq_sym(Q.add(a, Q.zero()), a, Q.add_zero_r(a))),
    Q.le_trans(Q.add(a, Q.zero()), Q.add(a, b), Q.zero(),
      Q.le_add_le(a, a, Q.zero(), b, Q.le_refl(a), hb),
      Q.le_of_eq(Q.add(a, b), Q.zero(), hSum)))
  Q.le_antisymm(a, Q.zero(), hLe, ha)

def Q.add_nonneg_eq_zero_right(+a: Q, +b: Q, ha: Q.nonneg(a), hb: Q.nonneg(b), hSum: Q.eq(Q.add(a, b), Q.zero())) -> Q.eq(b, Q.zero()):
  Q.add_nonneg_eq_zero_left(b, a, hb, ha, Q.eq_trans(Q.add(b, a), Q.add(a, b), Q.zero(), Q.add_comm(b, a), hSum))

def Q.mul_zero_r(+a: Q) -> Q.eq(Q.mul(a, Q.zero()), Q.zero()):
  match a:
    case Q{Z{ap, an}, ad}:
      +p0 = BNat.add(BNat.mul(ap, BZ{}), BNat.mul(an, BZ{}))
      +eP0 = Equal.trans(BNat, p0, BNat.add(BZ{}, BZ{}), BZ{},
        Equal.trans(BNat, p0, BNat.add(BZ{}, BNat.mul(an, BZ{})), BNat.add(BZ{}, BZ{}),
          Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(an, BZ{})), BNat.mul(ap, BZ{}), BZ{}, BNat.mul_zero_r(ap)),
          Equal.cong(BNat, BNat, t => BNat.add(BZ{}, t), BNat.mul(an, BZ{}), BZ{}, BNat.mul_zero_r(an))),
        {==})
      eL = Equal.trans(BNat, BNat.add(BNat.mul(p0, BP{P1{}}), BZ{}), BNat.mul(p0, BP{P1{}}), BZ{},
        BNat.add_zero_r(BNat.mul(p0, BP{P1{}})),
        Equal.trans(BNat, BNat.mul(p0, BP{P1{}}), p0, BZ{}, BNat.mul_one_r(p0), eP0))
      eR = Equal.trans(BNat, BNat.mul(p0, BP{P1{}}), p0, BZ{}, BNat.mul_one_r(p0), eP0)
      Equal.trans(BNat, BNat.add(BNat.mul(p0, BP{P1{}}), BZ{}), BZ{}, BNat.mul(p0, BP{P1{}}), eL, Equal.sym(BNat, BNat.mul(p0, BP{P1{}}), BZ{}, eR))

def Q.mul_zero_l(+a: Q) -> Q.eq(Q.mul(Q.zero(), a), Q.zero()):
  Q.eq_trans(Q.mul(Q.zero(), a), Q.mul(a, Q.zero()), Q.zero(), Q.mul_comm(Q.zero(), a), Q.mul_zero_r(a))

def Q.mul_one_r(+a: Q) -> Q.eq(Q.mul(a, Q.one()), a):
  match a:
    case Q{Z{ap, an}, ad}:
      eD = Pos.mul_one_r(ad)
      eP = Equal.trans(BNat, BNat.add(BNat.mul(ap, BP{P1{}}), BNat.mul(an, BZ{})), BNat.add(ap, BZ{}), ap,
        Equal.trans(BNat, BNat.add(BNat.mul(ap, BP{P1{}}), BNat.mul(an, BZ{})), BNat.add(ap, BNat.mul(an, BZ{})), BNat.add(ap, BZ{}),
          Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(an, BZ{})), BNat.mul(ap, BP{P1{}}), ap, BNat.mul_one_r(ap)),
          Equal.cong(BNat, BNat, t => BNat.add(ap, t), BNat.mul(an, BZ{}), BZ{}, BNat.mul_zero_r(an))),
        BNat.add_zero_r(ap))
      eN = Equal.trans(BNat, BNat.add(BNat.mul(ap, BZ{}), BNat.mul(an, BP{P1{}})), BNat.add(BZ{}, an), an,
        Equal.trans(BNat, BNat.add(BNat.mul(ap, BZ{}), BNat.mul(an, BP{P1{}})), BNat.add(BZ{}, BNat.mul(an, BP{P1{}})), BNat.add(BZ{}, an),
          Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(an, BP{P1{}})), BNat.mul(ap, BZ{}), BZ{}, BNat.mul_zero_r(ap)),
          Equal.cong(BNat, BNat, t => BNat.add(BZ{}, t), BNat.mul(an, BP{P1{}}), an, BNat.mul_one_r(an))),
        {==})
      eZ = Z.mk_cong(
        BNat.add(BNat.mul(ap, BP{P1{}}), BNat.mul(an, BZ{})), ap,
        BNat.add(BNat.mul(ap, BZ{}), BNat.mul(an, BP{P1{}})), an, eP, eN)
      +num1 = Q.num(Q.mul(Q{Z{ap, an}, ad}, Q.one()))
      Z.eq_rw(
        Z.mul_pos(ad, Z{ap, an}), Z.mul_pos(ad, num1),
        Z.mul_pos(ad, Z{ap, an}), Z.mul_pos(Pos.mul(ad, P1{}), Z{ap, an}),
        Equal.cong(Z, Z, t => Z.mul_pos(ad, t), Z{ap, an}, num1, Equal.sym(Z, num1, Z{ap, an}, eZ)),
        Equal.cong(Pos, Z, t => Z.mul_pos(t, Z{ap, an}), ad, Pos.mul(ad, P1{}), Equal.sym(Pos, Pos.mul(ad, P1{}), ad, eD)),
        Z.eq_refl(Z.mul_pos(ad, Z{ap, an})))

def Q.mul_one_l(+a: Q) -> Q.eq(Q.mul(Q.one(), a), a):
  Q.eq_trans(Q.mul(Q.one(), a), Q.mul(a, Q.one()), a, Q.mul_comm(Q.one(), a), Q.mul_one_r(a))

def Q.mul_assoc(+a: Q, +b: Q, +c: Q) -> Q.eq(Q.mul(Q.mul(a, b), c), Q.mul(a, Q.mul(b, c))):
  match a b c:
    case Q{an, ad} Q{bn, bd} Q{cn, cd}:
      eD = Pos.mul_assoc(ad, bd, cd)
      eZ = Z.mul_assoc(an, bn, cn)
      Z.eq_rw(
        Z.mul_pos(Pos.mul(Pos.mul(ad, bd), cd), Z.mul(Z.mul(an, bn), cn)),
        Z.mul_pos(Pos.mul(ad, Pos.mul(bd, cd)), Z.mul(Z.mul(an, bn), cn)),
        Z.mul_pos(Pos.mul(Pos.mul(ad, bd), cd), Z.mul(Z.mul(an, bn), cn)),
        Z.mul_pos(Pos.mul(Pos.mul(ad, bd), cd), Z.mul(an, Z.mul(bn, cn))),
        Equal.cong(Pos, Z, t => Z.mul_pos(t, Z.mul(Z.mul(an, bn), cn)), Pos.mul(Pos.mul(ad, bd), cd), Pos.mul(ad, Pos.mul(bd, cd)), eD),
        Equal.cong(Z, Z, t => Z.mul_pos(Pos.mul(Pos.mul(ad, bd), cd), t), Z.mul(Z.mul(an, bn), cn), Z.mul(an, Z.mul(bn, cn)), eZ),
        Z.eq_refl(Z.mul_pos(Pos.mul(Pos.mul(ad, bd), cd), Z.mul(Z.mul(an, bn), cn))))

def Q.mul_neg_r(+a: Q, +b: Q) -> Q.eq(Q.mul(a, Q.neg(b)), Q.neg(Q.mul(a, b))):
  match a b:
    case Q{Z{ap, an}, ad} Q{Z{bp, bn}, bd}:
      Q.eq_refl(Q.mul(Q{Z{ap, an}, ad}, Q.neg(Q{Z{bp, bn}, bd})))

def Q.mul_neg_l(+a: Q, +b: Q) -> Q.eq(Q.mul(Q.neg(a), b), Q.neg(Q.mul(a, b))):
  Q.eq_trans(Q.mul(Q.neg(a), b), Q.mul(b, Q.neg(a)), Q.neg(Q.mul(a, b)),
    Q.mul_comm(Q.neg(a), b),
    Q.eq_trans(Q.mul(b, Q.neg(a)), Q.neg(Q.mul(b, a)), Q.neg(Q.mul(a, b)),
      Q.mul_neg_r(b, a),
      Q.neg_congr(Q.mul(b, a), Q.mul(a, b), Q.mul_comm(b, a))))

def Q.mul_neg_neg(+a: Q, +b: Q) -> Q.eq(Q.mul(Q.neg(a), Q.neg(b)), Q.mul(a, b)):
  Q.eq_trans(Q.mul(Q.neg(a), Q.neg(b)), Q.neg(Q.mul(a, Q.neg(b))), Q.mul(a, b),
    Q.mul_neg_l(a, Q.neg(b)),
    Q.eq_trans(Q.neg(Q.mul(a, Q.neg(b))), Q.neg(Q.neg(Q.mul(a, b))), Q.mul(a, b),
      Q.neg_congr(Q.mul(a, Q.neg(b)), Q.neg(Q.mul(a, b)), Q.mul_neg_r(a, b)),
      Q.neg_neg(Q.mul(a, b))))

def Q.mul_add(+a: Q, +b: Q, +c: Q) -> Q.eq(Q.mul(a, Q.add(b, c)), Q.add(Q.mul(a, b), Q.mul(a, c))):
  match a b c:
    case Q{an, dA} Q{bn, dB} Q{cn, dC}:
      +D = Pos.mul(dA, Pos.mul(dB, dC))
      +S = Z.add(Z.mul_pos(dC, Z.mul(an, bn)), Z.mul_pos(dB, Z.mul(an, cn)))
      eRHS_den = Equal.trans(Pos,
        Pos.mul(Pos.mul(dA, dB), Pos.mul(dA, dC)),
        Pos.mul(Pos.mul(dA, dA), Pos.mul(dB, dC)),
        Pos.mul(D, dA),
        Pos.mul4(dA, dB, dA, dC),
        Equal.trans(Pos,
          Pos.mul(Pos.mul(dA, dA), Pos.mul(dB, dC)),
          Pos.mul(dA, Pos.mul(dA, Pos.mul(dB, dC))),
          Pos.mul(D, dA),
          Pos.mul_assoc(dA, dA, Pos.mul(dB, dC)),
          Equal.trans(Pos,
            Pos.mul(dA, Pos.mul(dA, Pos.mul(dB, dC))),
            Pos.mul(dA, Pos.mul(Pos.mul(dB, dC), dA)),
            Pos.mul(D, dA),
            Equal.cong(Pos, Pos, t => Pos.mul(dA, t), Pos.mul(dA, Pos.mul(dB, dC)), Pos.mul(Pos.mul(dB, dC), dA), Pos.mul_comm(dA, Pos.mul(dB, dC))),
            Equal.sym(Pos, Pos.mul(D, dA), Pos.mul(dA, Pos.mul(Pos.mul(dB, dC), dA)), Pos.mul_assoc(dA, Pos.mul(dB, dC), dA)))))
      eLHS_num = Equal.trans(Z,
        Z.mul(an, Z.add(Z.mul_pos(dC, bn), Z.mul_pos(dB, cn))),
        Z.add(Z.mul(an, Z.mul_pos(dC, bn)), Z.mul(an, Z.mul_pos(dB, cn))),
        S,
        Z.mul_add_r(an, Z.mul_pos(dC, bn), Z.mul_pos(dB, cn)),
        Equal.trans(Z,
          Z.add(Z.mul(an, Z.mul_pos(dC, bn)), Z.mul(an, Z.mul_pos(dB, cn))),
          Z.add(Z.mul_pos(dC, Z.mul(an, bn)), Z.mul(an, Z.mul_pos(dB, cn))),
          S,
          Equal.cong(Z, Z, t => Z.add(t, Z.mul(an, Z.mul_pos(dB, cn))), Z.mul(an, Z.mul_pos(dC, bn)), Z.mul_pos(dC, Z.mul(an, bn)), Z.mul_mul_pos(dC, an, bn)),
          Equal.cong(Z, Z, t => Z.add(Z.mul_pos(dC, Z.mul(an, bn)), t), Z.mul(an, Z.mul_pos(dB, cn)), Z.mul_pos(dB, Z.mul(an, cn)), Z.mul_mul_pos(dB, an, cn))))
      t1 = Equal.trans(Z,
        Z.mul_pos(Pos.mul(dA, dC), Z.mul(an, bn)),
        Z.mul_pos(Pos.mul(dC, dA), Z.mul(an, bn)),
        Z.mul_pos(dA, Z.mul_pos(dC, Z.mul(an, bn))),
        Equal.cong(Pos, Z, t => Z.mul_pos(t, Z.mul(an, bn)), Pos.mul(dA, dC), Pos.mul(dC, dA), Pos.mul_comm(dA, dC)),
        Equal.sym(Z, Z.mul_pos(dA, Z.mul_pos(dC, Z.mul(an, bn))), Z.mul_pos(Pos.mul(dC, dA), Z.mul(an, bn)), Z.mul_pos_assoc(dC, dA, Z.mul(an, bn))))
      t2 = Equal.trans(Z,
        Z.mul_pos(Pos.mul(dA, dB), Z.mul(an, cn)),
        Z.mul_pos(Pos.mul(dB, dA), Z.mul(an, cn)),
        Z.mul_pos(dA, Z.mul_pos(dB, Z.mul(an, cn))),
        Equal.cong(Pos, Z, t => Z.mul_pos(t, Z.mul(an, cn)), Pos.mul(dA, dB), Pos.mul(dB, dA), Pos.mul_comm(dA, dB)),
        Equal.sym(Z, Z.mul_pos(dA, Z.mul_pos(dB, Z.mul(an, cn))), Z.mul_pos(Pos.mul(dB, dA), Z.mul(an, cn)), Z.mul_pos_assoc(dB, dA, Z.mul(an, cn))))
      eRHS_num = Equal.trans(Z,
        Z.add(Z.mul_pos(Pos.mul(dA, dC), Z.mul(an, bn)), Z.mul_pos(Pos.mul(dA, dB), Z.mul(an, cn))),
        Z.add(Z.mul_pos(dA, Z.mul_pos(dC, Z.mul(an, bn))), Z.mul_pos(dA, Z.mul_pos(dB, Z.mul(an, cn)))),
        Z.mul_pos(dA, S),
        Equal.trans(Z,
          Z.add(Z.mul_pos(Pos.mul(dA, dC), Z.mul(an, bn)), Z.mul_pos(Pos.mul(dA, dB), Z.mul(an, cn))),
          Z.add(Z.mul_pos(dA, Z.mul_pos(dC, Z.mul(an, bn))), Z.mul_pos(Pos.mul(dA, dB), Z.mul(an, cn))),
          Z.add(Z.mul_pos(dA, Z.mul_pos(dC, Z.mul(an, bn))), Z.mul_pos(dA, Z.mul_pos(dB, Z.mul(an, cn)))),
          Equal.cong(Z, Z, t => Z.add(t, Z.mul_pos(Pos.mul(dA, dB), Z.mul(an, cn))), Z.mul_pos(Pos.mul(dA, dC), Z.mul(an, bn)), Z.mul_pos(dA, Z.mul_pos(dC, Z.mul(an, bn))), t1),
          Equal.cong(Z, Z, t => Z.add(Z.mul_pos(dA, Z.mul_pos(dC, Z.mul(an, bn))), t), Z.mul_pos(Pos.mul(dA, dB), Z.mul(an, cn)), Z.mul_pos(dA, Z.mul_pos(dB, Z.mul(an, cn))), t2)),
        Equal.sym(Z, Z.mul_pos(dA, S), Z.add(Z.mul_pos(dA, Z.mul_pos(dC, Z.mul(an, bn))), Z.mul_pos(dA, Z.mul_pos(dB, Z.mul(an, cn)))), Z.mul_pos_add(dA, Z.mul_pos(dC, Z.mul(an, bn)), Z.mul_pos(dB, Z.mul(an, cn)))))
      +lhsZ = Z.mul_pos(Pos.mul(Pos.mul(dA, dB), Pos.mul(dA, dC)), Z.mul(an, Z.add(Z.mul_pos(dC, bn), Z.mul_pos(dB, cn))))
      +rhsZ = Z.mul_pos(D, Z.add(Z.mul_pos(Pos.mul(dA, dC), Z.mul(an, bn)), Z.mul_pos(Pos.mul(dA, dB), Z.mul(an, cn))))
      hL = Equal.trans(Z, lhsZ, Z.mul_pos(Pos.mul(D, dA), Z.mul(an, Z.add(Z.mul_pos(dC, bn), Z.mul_pos(dB, cn)))), Z.mul_pos(Pos.mul(D, dA), S),
        Equal.cong(Pos, Z, t => Z.mul_pos(t, Z.mul(an, Z.add(Z.mul_pos(dC, bn), Z.mul_pos(dB, cn)))), Pos.mul(Pos.mul(dA, dB), Pos.mul(dA, dC)), Pos.mul(D, dA), eRHS_den),
        Equal.cong(Z, Z, t => Z.mul_pos(Pos.mul(D, dA), t), Z.mul(an, Z.add(Z.mul_pos(dC, bn), Z.mul_pos(dB, cn))), S, eLHS_num))
      hR = Equal.trans(Z, rhsZ, Z.mul_pos(D, Z.mul_pos(dA, S)), Z.mul_pos(Pos.mul(D, dA), S),
        Equal.cong(Z, Z, t => Z.mul_pos(D, t), Z.add(Z.mul_pos(Pos.mul(dA, dC), Z.mul(an, bn)), Z.mul_pos(Pos.mul(dA, dB), Z.mul(an, cn))), Z.mul_pos(dA, S), eRHS_num),
        Equal.trans(Z, Z.mul_pos(D, Z.mul_pos(dA, S)), Z.mul_pos(Pos.mul(dA, D), S), Z.mul_pos(Pos.mul(D, dA), S),
          Z.mul_pos_assoc(dA, D, S),
          Equal.cong(Pos, Z, t => Z.mul_pos(t, S), Pos.mul(dA, D), Pos.mul(D, dA), Pos.mul_comm(dA, D))))
      Z.eq_rw(
        Z.mul_pos(Pos.mul(D, dA), S), lhsZ,
        Z.mul_pos(Pos.mul(D, dA), S), rhsZ,
        Equal.sym(Z, lhsZ, Z.mul_pos(Pos.mul(D, dA), S), hL),
        Equal.sym(Z, rhsZ, Z.mul_pos(Pos.mul(D, dA), S), hR),
        Z.eq_refl(Z.mul_pos(Pos.mul(D, dA), S)))

def Q.mul_sub(+a: Q, +b: Q, +c: Q) -> Q.eq(Q.mul(a, Q.sub(b, c)), Q.sub(Q.mul(a, b), Q.mul(a, c))):
  Q.eq_trans(Q.mul(a, Q.sub(b, c)), Q.add(Q.mul(a, b), Q.mul(a, Q.neg(c))), Q.sub(Q.mul(a, b), Q.mul(a, c)),
    Q.mul_add(a, b, Q.neg(c)),
    Q.add_congr(Q.mul(a, b), Q.mul(a, b), Q.mul(a, Q.neg(c)), Q.neg(Q.mul(a, c)), Q.eq_refl(Q.mul(a, b)), Q.mul_neg_r(a, c)))

def Q.add_mul_r(+a: Q, +b: Q, +c: Q) -> Q.eq(Q.mul(Q.add(a, b), c), Q.add(Q.mul(a, c), Q.mul(b, c))):
  Q.eq_trans(Q.mul(Q.add(a, b), c), Q.mul(c, Q.add(a, b)), Q.add(Q.mul(a, c), Q.mul(b, c)),
    Q.mul_comm(Q.add(a, b), c),
    Q.eq_trans(Q.mul(c, Q.add(a, b)), Q.add(Q.mul(c, a), Q.mul(c, b)), Q.add(Q.mul(a, c), Q.mul(b, c)),
      Q.mul_add(c, a, b),
      Q.add_congr(Q.mul(c, a), Q.mul(a, c), Q.mul(c, b), Q.mul(b, c), Q.mul_comm(c, a), Q.mul_comm(c, b))))

def Q.sub_mul_r(+a: Q, +b: Q, +c: Q) -> Q.eq(Q.mul(Q.sub(a, b), c), Q.sub(Q.mul(a, c), Q.mul(b, c))):
  Q.eq_trans(Q.mul(Q.sub(a, b), c), Q.add(Q.mul(a, c), Q.mul(Q.neg(b), c)), Q.sub(Q.mul(a, c), Q.mul(b, c)),
    Q.add_mul_r(a, Q.neg(b), c),
    Q.add_congr(Q.mul(a, c), Q.mul(a, c), Q.mul(Q.neg(b), c), Q.neg(Q.mul(b, c)), Q.eq_refl(Q.mul(a, c)), Q.mul_neg_l(b, c)))

def Q.split_mul(+a: Q, +x: Q) -> Q.eq(Q.mul(a, x), Q.sub(Q.mul(x, Q{Z.of_bnat(Z.p(Q.num(a))), Q.den(a)}), Q.mul(x, Q{Z.of_bnat(Z.n(Q.num(a))), Q.den(a)}))):
  match a x:
    case Q{Z{ap, an}, dA} Q{Z{xp, xn}, dX}:
      ep = Equal.trans(BNat,
        BNat.add(BNat.mul(ap, xp), BNat.mul(an, xn)),
        BNat.add(BNat.mul(xp, ap), BNat.mul(an, xn)),
        BNat.add(BNat.add(BNat.mul(xp, ap), BNat.mul(xn, BZ{})), BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, an))),
        Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(an, xn)), BNat.mul(ap, xp), BNat.mul(xp, ap), BNat.mul_comm(ap, xp)),
        Equal.trans(BNat,
          BNat.add(BNat.mul(xp, ap), BNat.mul(an, xn)),
          BNat.add(BNat.add(BNat.mul(xp, ap), BNat.mul(xn, BZ{})), BNat.mul(an, xn)),
          BNat.add(BNat.add(BNat.mul(xp, ap), BNat.mul(xn, BZ{})), BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, an))),
          Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(an, xn)), BNat.mul(xp, ap), BNat.add(BNat.mul(xp, ap), BNat.mul(xn, BZ{})),
            Equal.sym(BNat, BNat.add(BNat.mul(xp, ap), BNat.mul(xn, BZ{})), BNat.mul(xp, ap),
              Equal.trans(BNat, BNat.add(BNat.mul(xp, ap), BNat.mul(xn, BZ{})), BNat.add(BNat.mul(xp, ap), BZ{}), BNat.mul(xp, ap),
                Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(xp, ap), t), BNat.mul(xn, BZ{}), BZ{}, BNat.mul_zero_r(xn)),
                BNat.add_zero_r(BNat.mul(xp, ap))))),
          Equal.cong(BNat, BNat, t => BNat.add(BNat.add(BNat.mul(xp, ap), BNat.mul(xn, BZ{})), t), BNat.mul(an, xn), BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, an)),
            Equal.trans(BNat, BNat.mul(an, xn), BNat.mul(xn, an), BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, an)),
              BNat.mul_comm(an, xn),
              Equal.sym(BNat, BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, an)), BNat.mul(xn, an),
                Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(xn, an)), BNat.mul(xp, BZ{}), BZ{}, BNat.mul_zero_r(xp)))))))
      en = Equal.trans(BNat,
        BNat.add(BNat.mul(ap, xn), BNat.mul(an, xp)),
        BNat.add(BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, ap)), BNat.mul(an, xp)),
        BNat.add(BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, ap)), BNat.add(BNat.mul(xp, an), BNat.mul(xn, BZ{}))),
        Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(an, xp)), BNat.mul(ap, xn), BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, ap)),
          Equal.trans(BNat, BNat.mul(ap, xn), BNat.mul(xn, ap), BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, ap)),
            BNat.mul_comm(ap, xn),
            Equal.sym(BNat, BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, ap)), BNat.mul(xn, ap),
              Equal.cong(BNat, BNat, t => BNat.add(t, BNat.mul(xn, ap)), BNat.mul(xp, BZ{}), BZ{}, BNat.mul_zero_r(xp))))),
        Equal.cong(BNat, BNat, t => BNat.add(BNat.add(BNat.mul(xp, BZ{}), BNat.mul(xn, ap)), t), BNat.mul(an, xp), BNat.add(BNat.mul(xp, an), BNat.mul(xn, BZ{})),
          Equal.trans(BNat, BNat.mul(an, xp), BNat.mul(xp, an), BNat.add(BNat.mul(xp, an), BNat.mul(xn, BZ{})),
            BNat.mul_comm(an, xp),
            Equal.sym(BNat, BNat.add(BNat.mul(xp, an), BNat.mul(xn, BZ{})), BNat.mul(xp, an),
              Equal.trans(BNat, BNat.add(BNat.mul(xp, an), BNat.mul(xn, BZ{})), BNat.add(BNat.mul(xp, an), BZ{}), BNat.mul(xp, an),
                Equal.cong(BNat, BNat, t => BNat.add(BNat.mul(xp, an), t), BNat.mul(xn, BZ{}), BZ{}, BNat.mul_zero_r(xn)),
                BNat.add_zero_r(BNat.mul(xp, an)))))))
      +zL = Z.mul(Z{ap, an}, Z{xp, xn})
      +zR = Z.sub(Z.mul(Z{xp, xn}, Z.of_bnat(ap)), Z.mul(Z{xp, xn}, Z.of_bnat(an)))
      eLHS_num = Z.mk_cong(Z.p(zL), Z.p(zR), Z.n(zL), Z.n(zR), ep, en)
      +D = Pos.mul(dX, dA)
      +subNum = Q.num(Q.sub(Q.mul(Q{Z{xp, xn}, dX}, Q{Z.of_bnat(ap), dA}), Q.mul(Q{Z{xp, xn}, dX}, Q{Z.of_bnat(an), dA})))
      eRnum = Equal.trans(Z, subNum, Z.mul_pos(D, zR), Z.mul_pos(D, zL),
        Equal.sym(Z, Z.mul_pos(D, zR), subNum, Z.mul_pos_add(D, Z.mul(Z{xp, xn}, Z.of_bnat(ap)), Z.neg(Z.mul(Z{xp, xn}, Z.of_bnat(an))))),
        Equal.cong(Z, Z, t => Z.mul_pos(D, t), zR, zL, Equal.sym(Z, zL, zR, eLHS_num)))
      eR = Equal.trans(Z,
        Z.mul_pos(Pos.mul(dA, dX), subNum),
        Z.mul_pos(Pos.mul(dA, dX), Z.mul_pos(D, zL)),
        Z.mul_pos(Pos.mul(D, D), zL),
        Equal.cong(Z, Z, t => Z.mul_pos(Pos.mul(dA, dX), t), subNum, Z.mul_pos(D, zL), eRnum),
        Equal.trans(Z,
          Z.mul_pos(Pos.mul(dA, dX), Z.mul_pos(D, zL)),
          Z.mul_pos(Pos.mul(D, Pos.mul(dA, dX)), zL),
          Z.mul_pos(Pos.mul(D, D), zL),
          Z.mul_pos_assoc(D, Pos.mul(dA, dX), zL),
          Equal.cong(Pos, Z, t => Z.mul_pos(t, zL), Pos.mul(D, Pos.mul(dA, dX)), Pos.mul(D, D),
            Equal.cong(Pos, Pos, t => Pos.mul(D, t), Pos.mul(dA, dX), D, Pos.mul_comm(dA, dX)))))
      Z.eq_rw(
        Z.mul_pos(Pos.mul(D, D), zL), Z.mul_pos(Pos.mul(D, D), zL),
        Z.mul_pos(Pos.mul(D, D), zL), Z.mul_pos(Pos.mul(dA, dX), subNum),
        {==}, Equal.sym(Z, Z.mul_pos(Pos.mul(dA, dX), subNum), Z.mul_pos(Pos.mul(D, D), zL), eR),
        Z.eq_refl(Z.mul_pos(Pos.mul(D, D), zL)))

def Q.mul_congr_r(+a: Q, +b: Q, +c: Q, +h: Q.eq(b, c)) -> Q.eq(Q.mul(a, b), Q.mul(a, c)):
  +aP = {Q{Z.of_bnat(Z.p(Q.num(a))), Q.den(a)} : Q}
  +aN = {Q{Z.of_bnat(Z.n(Q.num(a))), Q.den(a)} : Q}
  +nP = Q.nonneg_of_bnat(Z.p(Q.num(a)), Q.den(a))
  +nN = Q.nonneg_of_bnat(Z.n(Q.num(a)), Q.den(a))
  hP = Q.le_antisymm(Q.mul(b, aP), Q.mul(c, aP),
    Q.le_mul_nonneg(b, c, aP, Q.le_of_eq(b, c, h), nP),
    Q.le_mul_nonneg(c, b, aP, Q.le_of_eq(c, b, Q.eq_sym(b, c, h)), nP))
  hN = Q.le_antisymm(Q.mul(b, aN), Q.mul(c, aN),
    Q.le_mul_nonneg(b, c, aN, Q.le_of_eq(b, c, h), nN),
    Q.le_mul_nonneg(c, b, aN, Q.le_of_eq(c, b, Q.eq_sym(b, c, h)), nN))
  Q.eq_trans(Q.mul(a, b), Q.sub(Q.mul(b, aP), Q.mul(b, aN)), Q.mul(a, c),
    Q.split_mul(a, b),
    Q.eq_trans(Q.sub(Q.mul(b, aP), Q.mul(b, aN)), Q.sub(Q.mul(c, aP), Q.mul(c, aN)), Q.mul(a, c),
      Q.sub_congr(Q.mul(b, aP), Q.mul(c, aP), Q.mul(b, aN), Q.mul(c, aN), hP, hN),
      Q.eq_sym(Q.mul(a, c), Q.sub(Q.mul(c, aP), Q.mul(c, aN)), Q.split_mul(a, c))))

def Q.mul_congr(+a: Q, +a2: Q, +b: Q, +b2: Q, ha: Q.eq(a, a2), hb: Q.eq(b, b2)) -> Q.eq(Q.mul(a, b), Q.mul(a2, b2)):
  Q.eq_trans(Q.mul(a, b), Q.mul(a, b2), Q.mul(a2, b2),
    Q.mul_congr_r(a, b, b2, hb),
    Q.eq_trans(Q.mul(a, b2), Q.mul(b2, a), Q.mul(a2, b2),
      Q.mul_comm(a, b2),
      Q.eq_trans(Q.mul(b2, a), Q.mul(b2, a2), Q.mul(a2, b2),
        Q.mul_congr_r(b2, a, a2, ha),
        Q.mul_comm(b2, a2))))

def Q.mul_pos_eq_zero(+p: Q, +x: Q, +hp: Q.pos(p), +hx: Q.eq(Q.mul(p, x), Q.zero())) -> Q.eq(x, Q.zero()):
  h1 = Q.le_mul_pos_cancel_left(p, x, Q.zero(), hp,
    Q.le_trans(Q.mul(p, x), Q.zero(), Q.mul(p, Q.zero()),
      Q.le_of_eq(Q.mul(p, x), Q.zero(), hx),
      Q.le_of_eq(Q.zero(), Q.mul(p, Q.zero()), Q.eq_sym(Q.mul(p, Q.zero()), Q.zero(), Q.mul_zero_r(p)))))
  h2 = Q.le_mul_pos_cancel_left(p, Q.zero(), x, hp,
    Q.le_trans(Q.mul(p, Q.zero()), Q.zero(), Q.mul(p, x),
      Q.le_of_eq(Q.mul(p, Q.zero()), Q.zero(), Q.mul_zero_r(p)),
      Q.le_of_eq(Q.zero(), Q.mul(p, x), Q.eq_sym(Q.mul(p, x), Q.zero(), hx))))
  Q.le_antisymm(x, Q.zero(), h1, h2)

def Q.pos_mul_pos(+a: Q, +b: Q, +ha: Q.pos(a), +hb: Q.pos(b)) -> Q.pos(Q.mul(a, b)):
  ha0 = Q.le_of_lt(Q.zero(), a, ha)
  hb0 = Q.le_of_lt(Q.zero(), b, hb)
  hLe = Q.le_trans(Q.zero(), Q.mul(Q.zero(), b), Q.mul(a, b),
    Q.le_of_eq(Q.zero(), Q.mul(Q.zero(), b), Q.eq_sym(Q.mul(Q.zero(), b), Q.zero(), Q.mul_zero_l(b))),
    Q.le_mul_nonneg(Q.zero(), a, b, ha0, hb0))
  Q.lt_of_le_ne(Q.zero(), Q.mul(a, b), hLe, hZ => Q.lt_not_le(Q.zero(), b, hb, Q.le_of_eq(b, Q.zero(), Q.mul_pos_eq_zero(a, b, ha, Q.eq_sym(Q.zero(), Q.mul(a, b), hZ)))))

def Q.pos_sq(+a: Q, +ha: Q.pos(a)) -> Q.pos(Q.sq(a)):
  Q.pos_mul_pos(a, a, ha, ha)

def Q.pos_of_neg_lt(+a: Q, +h: Q.lt(a, Q.zero())) -> Q.pos(Q.neg(a)):
  haLe = Q.le_of_lt(a, Q.zero(), h)
  Q.lt_of_le_ne(Q.zero(), Q.neg(a), Q.neg_le_neg(a, Q.zero(), haLe),
    hZ => Q.lt_not_le(a, Q.zero(), h, Q.le_of_eq(Q.zero(), a, Q.eq_sym(a, Q.zero(), Q.eq_trans(a, Q.neg(Q.neg(a)), Q.zero(), Q.eq_sym(Q.neg(Q.neg(a)), a, Q.neg_neg(a)), Q.neg_congr(Q.neg(a), Q.zero(), Q.eq_sym(Q.zero(), Q.neg(a), hZ)))))))

def Q.lt_neg_of_pos(+a: Q, +h: Q.pos(a)) -> Q.lt(Q.neg(a), Q.zero()):
  ha0 = Q.le_of_lt(Q.zero(), a, h)
  Q.lt_of_le_ne(Q.neg(a), Q.zero(), Q.neg_le_neg(Q.zero(), a, ha0),
    hZ => Q.lt_not_le(Q.zero(), a, h, Q.le_of_eq(a, Q.zero(), Q.eq_trans(a, Q.neg(Q.neg(a)), Q.zero(), Q.eq_sym(Q.neg(Q.neg(a)), a, Q.neg_neg(a)), Q.neg_congr(Q.neg(a), Q.zero(), hZ)))))

def Q.lt_add_pos_r(+a: Q, +b: Q, +hb: Q.pos(b)) -> Q.lt(a, Q.add(a, b)):
  hb0 = Q.le_of_lt(Q.zero(), b, hb)
  hLe = Q.le_trans(a, Q.add(a, Q.zero()), Q.add(a, b),
    Q.le_of_eq(a, Q.add(a, Q.zero()), Q.eq_sym(Q.add(a, Q.zero()), a, Q.add_zero_r(a))),
    Q.le_add_le(a, a, Q.zero(), b, Q.le_refl(a), hb0))
  Q.lt_of_le_ne(a, Q.add(a, b), hLe,
    hEq => Q.lt_not_le(Q.zero(), b, hb, Q.le_add_cancel_left(b, Q.zero(), a,
      Q.le_trans(Q.add(a, b), a, Q.add(a, Q.zero()),
        Q.le_of_eq(Q.add(a, b), a, Q.eq_sym(a, Q.add(a, b), hEq)),
        Q.le_of_eq(a, Q.add(a, Q.zero()), Q.eq_sym(Q.add(a, Q.zero()), a, Q.add_zero_r(a)))))))

def Q.pos_add_nonneg(+a: Q, +b: Q, ha: Q.pos(a), hb: Q.nonneg(b)) -> Q.pos(Q.add(a, b)):
  hLe = Q.le_trans(a, Q.add(a, Q.zero()), Q.add(a, b),
    Q.le_of_eq(a, Q.add(a, Q.zero()), Q.eq_sym(Q.add(a, Q.zero()), a, Q.add_zero_r(a))),
    Q.le_add_le(a, a, Q.zero(), b, Q.le_refl(a), hb))
  Q.lt_le_trans(Q.zero(), a, Q.add(a, b), ha, hLe)

def Q.sq_nonneg.go(+x: Q, t: POr<&2, &2, Q.lt(Q.zero(), x), POr<&2, &2, Q.eq(Q.zero(), x), Q.lt(x, Q.zero())>>) -> Q.nonneg(Q.sq(x)):
  match t:
    case OrL{hpos}:
      +hx = Q.le_of_lt(Q.zero(), x, hpos)
      Q.le_trans(Q.zero(), Q.mul(Q.zero(), x), Q.sq(x),
        Q.le_of_eq(Q.zero(), Q.mul(Q.zero(), x), Q.eq_sym(Q.mul(Q.zero(), x), Q.zero(), Q.mul_zero_l(x))),
        Q.le_mul_nonneg(Q.zero(), x, x, hx, hx))
    case OrR{OrL{heq}}:
      +hz = Q.eq_sym(Q.zero(), x, heq)
      Q.le_of_eq(Q.zero(), Q.sq(x), Q.eq_sym(Q.sq(x), Q.zero(), Q.eq_trans(Q.sq(x), Q.mul(Q.zero(), Q.zero()), Q.zero(), Q.mul_congr(x, Q.zero(), x, Q.zero(), hz, hz), Q.mul_zero_l(Q.zero()))))
    case OrR{OrR{hneg}}:
      +hnn = Q.le_of_lt(Q.zero(), Q.neg(x), Q.pos_of_neg_lt(x, hneg))
      Q.le_trans(Q.zero(), Q.mul(Q.zero(), Q.neg(x)), Q.sq(x),
        Q.le_of_eq(Q.zero(), Q.mul(Q.zero(), Q.neg(x)), Q.eq_sym(Q.mul(Q.zero(), Q.neg(x)), Q.zero(), Q.mul_zero_l(Q.neg(x)))),
        Q.le_trans(Q.mul(Q.zero(), Q.neg(x)), Q.mul(Q.neg(x), Q.neg(x)), Q.sq(x),
          Q.le_mul_nonneg(Q.zero(), Q.neg(x), Q.neg(x), hnn, hnn),
          Q.le_of_eq(Q.mul(Q.neg(x), Q.neg(x)), Q.sq(x), Q.mul_neg_neg(x, x))))

def Q.sq_nonneg(+x: Q) -> Q.nonneg(Q.sq(x)):
  Q.sq_nonneg.go(x, Q.tri(Q.zero(), x))

def Q.nonneg_sub_of_le(+a: Q, +b: Q, h: Q.le(a, b)) -> Q.nonneg(Q.sub(b, a)):
  Q.le_trans(Q.zero(), Q.add(a, Q.neg(a)), Q.sub(b, a),
    Q.le_of_eq(Q.zero(), Q.add(a, Q.neg(a)), Q.eq_sym(Q.add(a, Q.neg(a)), Q.zero(), Q.add_neg_self(a))),
    Q.le_add_le(a, b, Q.neg(a), Q.neg(a), h, Q.le_refl(Q.neg(a))))

def Q.le_of_nonneg_sub(+a: Q, +b: Q, h: Q.nonneg(Q.sub(b, a))) -> Q.le(a, b):
  Q.le_trans(a, Q.add(Q.zero(), a), b,
    Q.le_of_eq(a, Q.add(Q.zero(), a), Q.eq_sym(Q.add(Q.zero(), a), a, Q.add_zero_l(a))),
    Q.le_trans(Q.add(Q.zero(), a), Q.add(Q.sub(b, a), a), b,
      Q.le_add_le(Q.zero(), Q.sub(b, a), a, a, h, Q.le_refl(a)),
      Q.le_of_eq(Q.add(Q.sub(b, a), a), b, Q.sub_add_cancel(b, a))))

def Q.pos_sub_of_lt(+a: Q, +b: Q, +h: Q.lt(a, b)) -> Q.pos(Q.sub(b, a)):
  hLe = Q.nonneg_sub_of_le(a, b, Q.le_of_lt(a, b, h))
  Q.lt_of_le_ne(Q.zero(), Q.sub(b, a), hLe,
    hZ => Q.lt_not_le(a, b, h, Q.le_of_eq(b, a, Q.eq_trans(b, Q.add(Q.sub(b, a), a), a,
      Q.eq_sym(Q.add(Q.sub(b, a), a), b, Q.sub_add_cancel(b, a)),
      Q.eq_trans(Q.add(Q.sub(b, a), a), Q.add(Q.zero(), a), a,
        Q.add_congr(Q.sub(b, a), Q.zero(), a, a, Q.eq_sym(Q.zero(), Q.sub(b, a), hZ), Q.eq_refl(a)),
        Q.add_zero_l(a))))))

def Q.lt_of_pos_sub(+a: Q, +b: Q, +h: Q.pos(Q.sub(b, a))) -> Q.lt(a, b):
  hLe = Q.le_of_nonneg_sub(a, b, Q.le_of_lt(Q.zero(), Q.sub(b, a), h))
  Q.lt_of_le_ne(a, b, hLe,
    heq => Q.lt_not_le(Q.zero(), Q.sub(b, a), h, Q.le_of_eq(Q.sub(b, a), Q.zero(),
      Q.eq_trans(Q.sub(b, a), Q.sub(a, a), Q.zero(),
        Q.sub_congr(b, a, a, a, Q.eq_sym(a, b, heq), Q.eq_refl(a)),
        Q.add_neg_self(a)))))

def Q.nonneg_zero() -> Q.nonneg(Q.zero()):
  Q.le_refl(Q.zero())

def Q.mul_nonneg(+a: Q, +b: Q, ha: Q.nonneg(a), hb: Q.nonneg(b)) -> Q.nonneg(Q.mul(a, b)):
  Q.le_trans(Q.zero(), Q.mul(Q.zero(), b), Q.mul(a, b),
    Q.le_of_eq(Q.zero(), Q.mul(Q.zero(), b), Q.eq_sym(Q.mul(Q.zero(), b), Q.zero(), Q.mul_zero_l(b))),
    Q.le_mul_nonneg(Q.zero(), a, b, ha, hb))

def Q.nonneg_add_pos(+a: Q, +b: Q, ha: Q.nonneg(a), hb: Q.pos(b)) -> Q.pos(Q.add(a, b)):
  Q.lt_rw(Q.zero(), Q.zero(), Q.add(b, a), Q.add(a, b), Q.eq_refl(Q.zero()), Q.add_comm(b, a), Q.pos_add_nonneg(b, a, hb, ha))

def Q.pos_add_pos(+a: Q, +b: Q, ha: Q.pos(a), hb: Q.pos(b)) -> Q.pos(Q.add(a, b)):
  Q.pos_add_nonneg(a, b, ha, Q.le_of_lt(Q.zero(), b, hb))

def Q.sub_eq_zero_of_eq(+a: Q, +b: Q, h: Q.eq(a, b)) -> Q.eq(Q.sub(a, b), Q.zero()):
  Q.eq_trans(Q.sub(a, b), Q.sub(b, b), Q.zero(),
    Q.sub_congr(a, b, b, b, h, Q.eq_refl(b)),
    Q.add_neg_self(b))

def Q.eq_of_sub_zero(+a: Q, +b: Q, h: Q.eq(Q.sub(a, b), Q.zero())) -> Q.eq(a, b):
  Q.eq_trans(a, Q.add(Q.sub(a, b), b), b,
    Q.eq_sym(Q.add(Q.sub(a, b), b), a, Q.sub_add_cancel(a, b)),
    Q.eq_trans(Q.add(Q.sub(a, b), b), Q.add(Q.zero(), b), b,
      Q.add_congr(Q.sub(a, b), Q.zero(), b, b, h, Q.eq_refl(b)),
      Q.add_zero_l(b)))

# Concrete `Q` constant lemmas

def Q.half_add_half() -> Q.eq(Q.add(Q.half(), Q.half()), Q.one()): {==}
def Q.mul_two_half() -> Q.eq(Q.mul(Q.two(), Q.half()), Q.one()): {==}
def Q.mul_half_two() -> Q.eq(Q.mul(Q.half(), Q.two()), Q.one()): {==}
def Q.pos_one() -> Q.pos(Q.one()): Q.lt_of_dec(Q.zero(), Q.one(), {==})
def Q.nonneg_one() -> Q.nonneg(Q.one()): Q.le_of_dec(Q.zero(), Q.one(), {==})
def Q.pos_half() -> Q.pos(Q.half()): Q.lt_of_dec(Q.zero(), Q.half(), {==})
def Q.pos_two() -> Q.pos(Q.two()): Q.lt_of_dec(Q.zero(), Q.two(), {==})
def Q.nonneg_half() -> Q.nonneg(Q.half()): Q.le_of_dec(Q.zero(), Q.half(), {==})


# ----------------------------------------------------------------------------
# 6. Positive Rationals (`PosQ`) & Complex Rationals (`CQ`)
# ----------------------------------------------------------------------------

type PosQ is Data:
  PosQ{num: Pos, den: Pos}

def PosQ.num(x: PosQ) -> Pos:
  PosQ{num, _} = x
  num

def PosQ.den(x: PosQ) -> Pos:
  PosQ{_, den} = x
  den

def PosQ.one() -> PosQ: PosQ{P1{}, P1{}}
def PosQ.two() -> PosQ: PosQ{Pos.two(), P1{}}
def PosQ.three() -> PosQ: PosQ{Pos.three(), P1{}}
def PosQ.five() -> PosQ: PosQ{Pos.five(), P1{}}
def PosQ.seven() -> PosQ: PosQ{Pos.seven(), P1{}}
def PosQ.eight() -> PosQ: PosQ{Pos.eight(), P1{}}
def PosQ.fifteen() -> PosQ: PosQ{Pos.fifteen(), P1{}}
def PosQ.half() -> PosQ: PosQ{P1{}, Pos.two()}
def PosQ.third() -> PosQ: PosQ{P1{}, Pos.three()}
def PosQ.two_thirds() -> PosQ: PosQ{Pos.two(), Pos.three()}
def PosQ.fifth() -> PosQ: PosQ{P1{}, Pos.five()}
def PosQ.one_quarter() -> PosQ: PosQ{P1{}, Pos.four()}
def PosQ.three_quarters() -> PosQ: PosQ{Pos.three(), Pos.four()}
def PosQ.twelfth() -> PosQ: PosQ{P1{}, Pos.twelve()}
def PosQ.fifteenth() -> PosQ: PosQ{P1{}, Pos.fifteen()}
def PosQ.thirtieth() -> PosQ: PosQ{P1{}, Pos.thirty()}
def PosQ.forty_fifth() -> PosQ: PosQ{P1{}, Pos.fortyfive()}
def PosQ.eight_fifteenths() -> PosQ: PosQ{Pos.eight(), Pos.fifteen()}
def PosQ.seven_fifteenths() -> PosQ: PosQ{Pos.seven(), Pos.fifteen()}
def PosQ.of_pos(p: Pos) -> PosQ: PosQ{p, P1{}}

def PosQ.add(+a: PosQ, +b: PosQ) -> PosQ:
  PosQ{an, ad} = a
  PosQ{bn, bd} = b
  PosQ{Pos.add(Pos.mul(an, bd), Pos.mul(bn, ad)), Pos.mul(ad, bd)}

def PosQ.mul(+a: PosQ, +b: PosQ) -> PosQ:
  PosQ{an, ad} = a
  PosQ{bn, bd} = b
  PosQ{Pos.mul(an, bn), Pos.mul(ad, bd)}

def PosQ.inv(x: PosQ) -> PosQ:
  PosQ{num, den} = x
  PosQ{den, num}

def PosQ.div(+a: PosQ, +b: PosQ) -> PosQ:
  PosQ.mul(a, PosQ.inv(b))

def PosQ.pow(+a: PosQ, k: Nat) -> PosQ:
  match k:
    case 0n:
      PosQ.one()
    case 1n+p:
      PosQ.mul(PosQ.pow(a, p), a)

def PosQ.eq(+a: PosQ, +b: PosQ) -> Data:
  {Pos.mul(PosQ.num(a), PosQ.den(b)) == Pos.mul(PosQ.num(b), PosQ.den(a)) : Pos}

def PosQ.le(+a: PosQ, +b: PosQ) -> Data:
  BNat.le(BP{Pos.mul(PosQ.num(a), PosQ.den(b))}, BP{Pos.mul(PosQ.num(b), PosQ.den(a))})

def PosQ.dec_le(+a: PosQ, +b: PosQ) -> Bool:
  Cmp.is_le(Pos.cmp(Pos.mul(PosQ.num(a), PosQ.den(b)), Pos.mul(PosQ.num(b), PosQ.den(a))))

def PosQ.le_of_dec(+a: PosQ, +b: PosQ, h: {PosQ.dec_le(a, b) == True{} : Bool}) -> PosQ.le(a, b):
  BNat.le_of_dec(BP{Pos.mul(PosQ.num(a), PosQ.den(b))}, BP{Pos.mul(PosQ.num(b), PosQ.den(a))}, h)

def Q.of_posq(x: PosQ) -> Q:
  PosQ{num, den} = x
  Q{Z.of_pos(num), den}

def Q.inv_posq(x: PosQ) -> Q:
  Q.of_posq(PosQ.inv(x))

def Q.div_posq(+a: Q, +d: PosQ) -> Q:
  Q.mul(a, Q.inv_posq(d))

def PosQ.prod(xs: List<&2, PosQ>) -> PosQ:
  match xs:
    case Nil{}:
      PosQ.one()
    case Con{x, rest}:
      PosQ.mul(x, PosQ.prod(rest))

def PosQ.map(~A: Data, ~f: A -> PosQ, xs: List<&2, A>) -> List<&2, PosQ>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{f(x), PosQ.map(~A, ~f, rest)}

def PosQ.eq_refl(+x: PosQ) -> PosQ.eq(x, x):
  {==}

def PosQ.eq_sym(+x: PosQ, +y: PosQ, h: PosQ.eq(x, y)) -> PosQ.eq(y, x):
  Equal.sym(Pos, Pos.mul(PosQ.num(x), PosQ.den(y)), Pos.mul(PosQ.num(y), PosQ.den(x)), h)

def PosQ.le_refl(+x: PosQ) -> PosQ.le(x, x):
  BNat.le_refl(BP{Pos.mul(PosQ.num(x), PosQ.den(x))})

def PosQ.le_of_eq(+x: PosQ, +y: PosQ, h: PosQ.eq(x, y)) -> PosQ.le(x, y):
  BNat.le_of_eq(BP{Pos.mul(PosQ.num(x), PosQ.den(y))}, BP{Pos.mul(PosQ.num(y), PosQ.den(x))}, Equal.cong(Pos, BNat, t => BP{t}, Pos.mul(PosQ.num(x), PosQ.den(y)), Pos.mul(PosQ.num(y), PosQ.den(x)), h))

def PosQ.le_antisymm(+x: PosQ, +y: PosQ, h1: PosQ.le(x, y), h2: PosQ.le(y, x)) -> PosQ.eq(x, y):
  BNat.bp_inj(Pos.mul(PosQ.num(x), PosQ.den(y)), Pos.mul(PosQ.num(y), PosQ.den(x)),
    BNat.le_antisymm(BP{Pos.mul(PosQ.num(x), PosQ.den(y))}, BP{Pos.mul(PosQ.num(y), PosQ.den(x))}, h1, h2))

def PosQ.le_trans(+x: PosQ, +y: PosQ, +z: PosQ, h1: PosQ.le(x, y), h2: PosQ.le(y, z)) -> PosQ.le(x, z):
  +xn = PosQ.num(x)
  +xd = PosQ.den(x)
  +yn = PosQ.num(y)
  +yd = PosQ.den(y)
  +zn = PosQ.num(z)
  +zd = PosQ.den(z)
  +yyd = Pos.mul(yn, yd)
  m = BNat.le_trans(
    BP{Pos.mul(Pos.mul(xn, yd), Pos.mul(yn, zd))},
    BP{Pos.mul(Pos.mul(yn, xd), Pos.mul(yn, zd))},
    BP{Pos.mul(Pos.mul(yn, xd), Pos.mul(zn, yd))},
    BNat.le_mul_r(BP{Pos.mul(xn, yd)}, BP{Pos.mul(yn, xd)}, BP{Pos.mul(yn, zd)}, h1),
    BNat.le_mul_l(BP{Pos.mul(yn, zd)}, BP{Pos.mul(zn, yd)}, BP{Pos.mul(yn, xd)}, h2))
  eL = Equal.trans(Pos,
    Pos.mul(Pos.mul(xn, yd), Pos.mul(yn, zd)),
    Pos.mul(xn, Pos.mul(yd, Pos.mul(yn, zd))),
    Pos.mul(Pos.mul(xn, zd), yyd),
    Pos.mul_assoc(xn, yd, Pos.mul(yn, zd)),
    Equal.trans(Pos,
      Pos.mul(xn, Pos.mul(yd, Pos.mul(yn, zd))),
      Pos.mul(xn, Pos.mul(zd, yyd)),
      Pos.mul(Pos.mul(xn, zd), yyd),
      Equal.cong(Pos, Pos, t => Pos.mul(xn, t), Pos.mul(yd, Pos.mul(yn, zd)), Pos.mul(zd, yyd),
        Equal.trans(Pos, Pos.mul(yd, Pos.mul(yn, zd)), Pos.mul(Pos.mul(yd, yn), zd), Pos.mul(zd, yyd),
          Equal.sym(Pos, Pos.mul(Pos.mul(yd, yn), zd), Pos.mul(yd, Pos.mul(yn, zd)), Pos.mul_assoc(yd, yn, zd)),
          Equal.trans(Pos, Pos.mul(Pos.mul(yd, yn), zd), Pos.mul(yyd, zd), Pos.mul(zd, yyd),
            Equal.cong(Pos, Pos, t => Pos.mul(t, zd), Pos.mul(yd, yn), yyd, Pos.mul_comm(yd, yn)),
            Pos.mul_comm(yyd, zd)))),
      Equal.sym(Pos, Pos.mul(Pos.mul(xn, zd), yyd), Pos.mul(xn, Pos.mul(zd, yyd)), Pos.mul_assoc(xn, zd, yyd))))
  eR = Equal.trans(Pos,
    Pos.mul(Pos.mul(yn, xd), Pos.mul(zn, yd)),
    Pos.mul(yn, Pos.mul(xd, Pos.mul(zn, yd))),
    Pos.mul(Pos.mul(zn, xd), yyd),
    Pos.mul_assoc(yn, xd, Pos.mul(zn, yd)),
    Equal.trans(Pos,
      Pos.mul(yn, Pos.mul(xd, Pos.mul(zn, yd))),
      Pos.mul(yn, Pos.mul(Pos.mul(zn, xd), yd)),
      Pos.mul(Pos.mul(zn, xd), yyd),
      Equal.cong(Pos, Pos, t => Pos.mul(yn, t), Pos.mul(xd, Pos.mul(zn, yd)), Pos.mul(Pos.mul(zn, xd), yd),
        Equal.trans(Pos, Pos.mul(xd, Pos.mul(zn, yd)), Pos.mul(Pos.mul(xd, zn), yd), Pos.mul(Pos.mul(zn, xd), yd),
          Equal.sym(Pos, Pos.mul(Pos.mul(xd, zn), yd), Pos.mul(xd, Pos.mul(zn, yd)), Pos.mul_assoc(xd, zn, yd)),
          Equal.cong(Pos, Pos, t => Pos.mul(t, yd), Pos.mul(xd, zn), Pos.mul(zn, xd), Pos.mul_comm(xd, zn)))),
      Equal.trans(Pos,
        Pos.mul(yn, Pos.mul(Pos.mul(zn, xd), yd)),
        Pos.mul(Pos.mul(yn, Pos.mul(zn, xd)), yd),
        Pos.mul(Pos.mul(zn, xd), yyd),
        Equal.sym(Pos, Pos.mul(Pos.mul(yn, Pos.mul(zn, xd)), yd), Pos.mul(yn, Pos.mul(Pos.mul(zn, xd), yd)), Pos.mul_assoc(yn, Pos.mul(zn, xd), yd)),
        Equal.trans(Pos,
          Pos.mul(Pos.mul(yn, Pos.mul(zn, xd)), yd),
          Pos.mul(Pos.mul(Pos.mul(zn, xd), yn), yd),
          Pos.mul(Pos.mul(zn, xd), yyd),
          Equal.cong(Pos, Pos, t => Pos.mul(t, yd), Pos.mul(yn, Pos.mul(zn, xd)), Pos.mul(Pos.mul(zn, xd), yn), Pos.mul_comm(yn, Pos.mul(zn, xd))),
          Pos.mul_assoc(Pos.mul(zn, xd), yn, yd)))))
  BNat.mul_pos_cancel_le(BP{Pos.mul(xn, zd)}, BP{Pos.mul(zn, xd)}, yyd,
    BNat.le_rw(
      BP{Pos.mul(Pos.mul(xn, yd), Pos.mul(yn, zd))}, BP{Pos.mul(Pos.mul(xn, zd), yyd)},
      BP{Pos.mul(Pos.mul(yn, xd), Pos.mul(zn, yd))}, BP{Pos.mul(Pos.mul(zn, xd), yyd)},
      Equal.cong(Pos, BNat, t => BP{t}, Pos.mul(Pos.mul(xn, yd), Pos.mul(yn, zd)), Pos.mul(Pos.mul(xn, zd), yyd), eL),
      Equal.cong(Pos, BNat, t => BP{t}, Pos.mul(Pos.mul(yn, xd), Pos.mul(zn, yd)), Pos.mul(Pos.mul(zn, xd), yyd), eR),
      m))

def PosQ.eq_trans(+x: PosQ, +y: PosQ, +z: PosQ, +h1: PosQ.eq(x, y), +h2: PosQ.eq(y, z)) -> PosQ.eq(x, z):
  PosQ.le_antisymm(x, z,
    PosQ.le_trans(x, y, z, PosQ.le_of_eq(x, y, h1), PosQ.le_of_eq(y, z, h2)),
    PosQ.le_trans(z, y, x, PosQ.le_of_eq(z, y, PosQ.eq_sym(y, z, h2)), PosQ.le_of_eq(y, x, PosQ.eq_sym(x, y, h1))))

def PosQ.le_mul_le(+a: PosQ, +b: PosQ, +c: PosQ, +d: PosQ, h1: PosQ.le(a, b), h2: PosQ.le(c, d)) -> PosQ.le(PosQ.mul(a, c), PosQ.mul(b, d)):
  match a b c d h1 h2:
    case PosQ{an, ad} PosQ{bn, bd} PosQ{cn, cd} PosQ{dn, dd} h1 h2:
      m = BNat.le_trans(
        BP{Pos.mul(Pos.mul(an, bd), Pos.mul(cn, dd))},
        BP{Pos.mul(Pos.mul(bn, ad), Pos.mul(cn, dd))},
        BP{Pos.mul(Pos.mul(bn, ad), Pos.mul(dn, cd))},
        BNat.le_mul_r(BP{Pos.mul(an, bd)}, BP{Pos.mul(bn, ad)}, BP{Pos.mul(cn, dd)}, h1),
        BNat.le_mul_l(BP{Pos.mul(cn, dd)}, BP{Pos.mul(dn, cd)}, BP{Pos.mul(bn, ad)}, h2))
      BNat.le_rw(
        BP{Pos.mul(Pos.mul(an, bd), Pos.mul(cn, dd))}, BP{Pos.mul(Pos.mul(an, cn), Pos.mul(bd, dd))},
        BP{Pos.mul(Pos.mul(bn, ad), Pos.mul(dn, cd))}, BP{Pos.mul(Pos.mul(bn, dn), Pos.mul(ad, cd))},
        Equal.cong(Pos, BNat, t => BP{t}, Pos.mul(Pos.mul(an, bd), Pos.mul(cn, dd)), Pos.mul(Pos.mul(an, cn), Pos.mul(bd, dd)), Pos.mul4(an, bd, cn, dd)),
        Equal.cong(Pos, BNat, t => BP{t}, Pos.mul(Pos.mul(bn, ad), Pos.mul(dn, cd)), Pos.mul(Pos.mul(bn, dn), Pos.mul(ad, cd)), Pos.mul4(bn, ad, dn, cd)),
        m)

def PosQ.mul_one_r(+a: PosQ) -> PosQ.eq(PosQ.mul(a, PosQ.one()), a):
  match a:
    case PosQ{an, ad}:
      Equal.trans(Pos, Pos.mul(Pos.mul(an, P1{}), ad), Pos.mul(an, ad), Pos.mul(an, Pos.mul(ad, P1{})),
        Equal.cong(Pos, Pos, t => Pos.mul(t, ad), Pos.mul(an, P1{}), an, Pos.mul_one_r(an)),
        Equal.cong(Pos, Pos, t => Pos.mul(an, t), ad, Pos.mul(ad, P1{}), Equal.sym(Pos, Pos.mul(ad, P1{}), ad, Pos.mul_one_r(ad))))

def PosQ.mul_one_l(+a: PosQ) -> PosQ.eq(PosQ.mul(PosQ.one(), a), a):
  match a:
    case PosQ{an, ad}:
      {==}

def PosQ.mul_comm(+a: PosQ, +b: PosQ) -> PosQ.eq(PosQ.mul(a, b), PosQ.mul(b, a)):
  match a b:
    case PosQ{an, ad} PosQ{bn, bd}:
      Equal.trans(Pos, Pos.mul(Pos.mul(an, bn), Pos.mul(bd, ad)), Pos.mul(Pos.mul(bn, an), Pos.mul(bd, ad)), Pos.mul(Pos.mul(bn, an), Pos.mul(ad, bd)),
        Equal.cong(Pos, Pos, t => Pos.mul(t, Pos.mul(bd, ad)), Pos.mul(an, bn), Pos.mul(bn, an), Pos.mul_comm(an, bn)),
        Equal.cong(Pos, Pos, t => Pos.mul(Pos.mul(bn, an), t), Pos.mul(bd, ad), Pos.mul(ad, bd), Pos.mul_comm(bd, ad)))

def PosQ.mul_assoc(+a: PosQ, +b: PosQ, +c: PosQ) -> PosQ.eq(PosQ.mul(PosQ.mul(a, b), c), PosQ.mul(a, PosQ.mul(b, c))):
  match a b c:
    case PosQ{an, ad} PosQ{bn, bd} PosQ{cn, cd}:
      Equal.trans(Pos,
        Pos.mul(Pos.mul(Pos.mul(an, bn), cn), Pos.mul(ad, Pos.mul(bd, cd))),
        Pos.mul(Pos.mul(an, Pos.mul(bn, cn)), Pos.mul(ad, Pos.mul(bd, cd))),
        Pos.mul(Pos.mul(an, Pos.mul(bn, cn)), Pos.mul(Pos.mul(ad, bd), cd)),
        Equal.cong(Pos, Pos, t => Pos.mul(t, Pos.mul(ad, Pos.mul(bd, cd))), Pos.mul(Pos.mul(an, bn), cn), Pos.mul(an, Pos.mul(bn, cn)), Pos.mul_assoc(an, bn, cn)),
        Equal.cong(Pos, Pos, t => Pos.mul(Pos.mul(an, Pos.mul(bn, cn)), t), Pos.mul(ad, Pos.mul(bd, cd)), Pos.mul(Pos.mul(ad, bd), cd), Equal.sym(Pos, Pos.mul(Pos.mul(ad, bd), cd), Pos.mul(ad, Pos.mul(bd, cd)), Pos.mul_assoc(ad, bd, cd))))

def PosQ.inv_cancel(+x: PosQ) -> PosQ.eq(PosQ.mul(x, PosQ.inv(x)), PosQ.one()):
  match x:
    case PosQ{xn, xd}:
      Equal.trans(Pos, Pos.mul(Pos.mul(xn, xd), P1{}), Pos.mul(xn, xd), Pos.mul(xd, xn),
        Pos.mul_one_r(Pos.mul(xn, xd)),
        Pos.mul_comm(xn, xd))

def PosQ.mul4(+a: PosQ, +b: PosQ, +c: PosQ, +d: PosQ) -> PosQ.eq(PosQ.mul(PosQ.mul(a, b), PosQ.mul(c, d)), PosQ.mul(PosQ.mul(a, c), PosQ.mul(b, d))):
  s = PosQ.le_trans(PosQ.mul(PosQ.mul(a, b), PosQ.mul(c, d)), PosQ.mul(a, PosQ.mul(b, PosQ.mul(c, d))), PosQ.mul(PosQ.mul(a, c), PosQ.mul(b, d)),
    PosQ.le_of_eq(PosQ.mul(PosQ.mul(a, b), PosQ.mul(c, d)), PosQ.mul(a, PosQ.mul(b, PosQ.mul(c, d))), PosQ.mul_assoc(a, b, PosQ.mul(c, d))),
    PosQ.le_trans(PosQ.mul(a, PosQ.mul(b, PosQ.mul(c, d))), PosQ.mul(a, PosQ.mul(c, PosQ.mul(b, d))), PosQ.mul(PosQ.mul(a, c), PosQ.mul(b, d)),
      PosQ.le_mul_le(a, a, PosQ.mul(b, PosQ.mul(c, d)), PosQ.mul(c, PosQ.mul(b, d)), PosQ.le_refl(a),
        PosQ.le_trans(PosQ.mul(b, PosQ.mul(c, d)), PosQ.mul(PosQ.mul(b, c), d), PosQ.mul(c, PosQ.mul(b, d)),
          PosQ.le_of_eq(PosQ.mul(b, PosQ.mul(c, d)), PosQ.mul(PosQ.mul(b, c), d), PosQ.eq_sym(PosQ.mul(PosQ.mul(b, c), d), PosQ.mul(b, PosQ.mul(c, d)), PosQ.mul_assoc(b, c, d))),
          PosQ.le_trans(PosQ.mul(PosQ.mul(b, c), d), PosQ.mul(PosQ.mul(c, b), d), PosQ.mul(c, PosQ.mul(b, d)),
            PosQ.le_mul_le(PosQ.mul(b, c), PosQ.mul(c, b), d, d, PosQ.le_of_eq(PosQ.mul(b, c), PosQ.mul(c, b), PosQ.mul_comm(b, c)), PosQ.le_refl(d)),
            PosQ.le_of_eq(PosQ.mul(PosQ.mul(c, b), d), PosQ.mul(c, PosQ.mul(b, d)), PosQ.mul_assoc(c, b, d))))),
      PosQ.le_of_eq(PosQ.mul(a, PosQ.mul(c, PosQ.mul(b, d))), PosQ.mul(PosQ.mul(a, c), PosQ.mul(b, d)), PosQ.eq_sym(PosQ.mul(PosQ.mul(a, c), PosQ.mul(b, d)), PosQ.mul(a, PosQ.mul(c, PosQ.mul(b, d))), PosQ.mul_assoc(a, c, PosQ.mul(b, d))))))
  r = PosQ.le_trans(PosQ.mul(PosQ.mul(a, c), PosQ.mul(b, d)), PosQ.mul(a, PosQ.mul(c, PosQ.mul(b, d))), PosQ.mul(PosQ.mul(a, b), PosQ.mul(c, d)),
    PosQ.le_of_eq(PosQ.mul(PosQ.mul(a, c), PosQ.mul(b, d)), PosQ.mul(a, PosQ.mul(c, PosQ.mul(b, d))), PosQ.mul_assoc(a, c, PosQ.mul(b, d))),
    PosQ.le_trans(PosQ.mul(a, PosQ.mul(c, PosQ.mul(b, d))), PosQ.mul(a, PosQ.mul(b, PosQ.mul(c, d))), PosQ.mul(PosQ.mul(a, b), PosQ.mul(c, d)),
      PosQ.le_mul_le(a, a, PosQ.mul(c, PosQ.mul(b, d)), PosQ.mul(b, PosQ.mul(c, d)), PosQ.le_refl(a),
        PosQ.le_trans(PosQ.mul(c, PosQ.mul(b, d)), PosQ.mul(PosQ.mul(c, b), d), PosQ.mul(b, PosQ.mul(c, d)),
          PosQ.le_of_eq(PosQ.mul(c, PosQ.mul(b, d)), PosQ.mul(PosQ.mul(c, b), d), PosQ.eq_sym(PosQ.mul(PosQ.mul(c, b), d), PosQ.mul(c, PosQ.mul(b, d)), PosQ.mul_assoc(c, b, d))),
          PosQ.le_trans(PosQ.mul(PosQ.mul(c, b), d), PosQ.mul(PosQ.mul(b, c), d), PosQ.mul(b, PosQ.mul(c, d)),
            PosQ.le_mul_le(PosQ.mul(c, b), PosQ.mul(b, c), d, d, PosQ.le_of_eq(PosQ.mul(c, b), PosQ.mul(b, c), PosQ.mul_comm(c, b)), PosQ.le_refl(d)),
            PosQ.le_of_eq(PosQ.mul(PosQ.mul(b, c), d), PosQ.mul(b, PosQ.mul(c, d)), PosQ.mul_assoc(b, c, d))))),
      PosQ.le_of_eq(PosQ.mul(a, PosQ.mul(b, PosQ.mul(c, d))), PosQ.mul(PosQ.mul(a, b), PosQ.mul(c, d)), PosQ.eq_sym(PosQ.mul(PosQ.mul(a, b), PosQ.mul(c, d)), PosQ.mul(a, PosQ.mul(b, PosQ.mul(c, d))), PosQ.mul_assoc(a, b, PosQ.mul(c, d))))))
  PosQ.le_antisymm(PosQ.mul(PosQ.mul(a, b), PosQ.mul(c, d)), PosQ.mul(PosQ.mul(a, c), PosQ.mul(b, d)), s, r)

def PosQ.pow_zero(+a: PosQ) -> PosQ.eq(PosQ.pow(a, 0n), PosQ.one()):
  {==}

def PosQ.pow_succ(+a: PosQ, +k: Nat) -> PosQ.eq(PosQ.pow(a, 1n+k), PosQ.mul(PosQ.pow(a, k), a)):
  PosQ.eq_refl(PosQ.mul(PosQ.pow(a, k), a))

def PosQ.q_pos(+x: PosQ) -> Q.pos(Q.of_posq(x)):
  match x:
    case PosQ{xn, xd}:
      e1 = Equal.trans(BNat, BNat.add(BP{Pos.mul(xn, P1{})}, BZ{}), BP{Pos.mul(xn, P1{})}, BP{xn},
        BNat.add_zero_r(BP{Pos.mul(xn, P1{})}),
        Equal.cong(Pos, BNat, t => BP{t}, Pos.mul(xn, P1{}), xn, Pos.mul_one_r(xn)))
      BNat.lt_rw(BZ{}, BZ{}, BP{xn}, BNat.add(BP{Pos.mul(xn, P1{})}, BZ{}), {==}, Equal.sym(BNat, BNat.add(BP{Pos.mul(xn, P1{})}, BZ{}), BP{xn}, e1), Pos.lt_to_bnat_lt.zero(xn))

def PosQ.q_nonneg(+x: PosQ) -> Q.nonneg(Q.of_posq(x)):
  Q.le_of_lt(Q.zero(), Q.of_posq(x), PosQ.q_pos(x))

def PosQ.q_eq_of_eq(+x: PosQ, +y: PosQ, h: PosQ.eq(x, y)) -> Q.eq(Q.of_posq(x), Q.of_posq(y)):
  match x y h:
    case PosQ{xn, xd} PosQ{yn, yd} h:
      eL = BNat.add_zero_r(BP{Pos.mul(xn, yd)})
      eR = BNat.add_zero_r(BP{Pos.mul(yn, xd)})
      Equal.trans(BNat, BNat.add(BP{Pos.mul(xn, yd)}, BZ{}), BP{Pos.mul(xn, yd)}, BNat.add(BP{Pos.mul(yn, xd)}, BZ{}),
        eL, Equal.trans(BNat, BP{Pos.mul(xn, yd)}, BP{Pos.mul(yn, xd)}, BNat.add(BP{Pos.mul(yn, xd)}, BZ{}),
          Equal.cong(Pos, BNat, t => BP{t}, Pos.mul(xn, yd), Pos.mul(yn, xd), h),
          Equal.sym(BNat, BNat.add(BP{Pos.mul(yn, xd)}, BZ{}), BP{Pos.mul(yn, xd)}, eR)))

def PosQ.eq_of_q_eq(+x: PosQ, +y: PosQ, h: Q.eq(Q.of_posq(x), Q.of_posq(y))) -> PosQ.eq(x, y):
  match x y h:
    case PosQ{xn, xd} PosQ{yn, yd} h:
      eL = Equal.sym(BNat, BNat.add(BP{Pos.mul(xn, yd)}, BZ{}), BP{Pos.mul(xn, yd)}, BNat.add_zero_r(BP{Pos.mul(xn, yd)}))
      eR = BNat.add_zero_r(BP{Pos.mul(yn, xd)})
      BNat.bp_inj(Pos.mul(xn, yd), Pos.mul(yn, xd),
        Equal.trans(BNat, BP{Pos.mul(xn, yd)}, BNat.add(BP{Pos.mul(xn, yd)}, BZ{}), BP{Pos.mul(yn, xd)}, eL, Equal.trans(BNat, BNat.add(BP{Pos.mul(xn, yd)}, BZ{}), BNat.add(BP{Pos.mul(yn, xd)}, BZ{}), BP{Pos.mul(yn, xd)}, h, eR)))

def PosQ.q_le_of_le(+x: PosQ, +y: PosQ, h: PosQ.le(x, y)) -> Q.le(Q.of_posq(x), Q.of_posq(y)):
  match x y h:
    case PosQ{xn, xd} PosQ{yn, yd} h:
      eL = Equal.sym(BNat, BNat.add(BP{Pos.mul(xn, yd)}, BZ{}), BP{Pos.mul(xn, yd)}, BNat.add_zero_r(BP{Pos.mul(xn, yd)}))
      eR = Equal.sym(BNat, BNat.add(BP{Pos.mul(yn, xd)}, BZ{}), BP{Pos.mul(yn, xd)}, BNat.add_zero_r(BP{Pos.mul(yn, xd)}))
      BNat.le_rw(BP{Pos.mul(xn, yd)}, BNat.add(BP{Pos.mul(xn, yd)}, BZ{}), BP{Pos.mul(yn, xd)}, BNat.add(BP{Pos.mul(yn, xd)}, BZ{}), eL, eR, h)

def PosQ.le_of_q_le(+x: PosQ, +y: PosQ, h: Q.le(Q.of_posq(x), Q.of_posq(y))) -> PosQ.le(x, y):
  match x y h:
    case PosQ{xn, xd} PosQ{yn, yd} h:
      eL = BNat.add_zero_r(BP{Pos.mul(xn, yd)})
      eR = BNat.add_zero_r(BP{Pos.mul(yn, xd)})
      BNat.le_rw(BNat.add(BP{Pos.mul(xn, yd)}, BZ{}), BP{Pos.mul(xn, yd)}, BNat.add(BP{Pos.mul(yn, xd)}, BZ{}), BP{Pos.mul(yn, xd)}, eL, eR, h)

def PosQ.q_add(+a: PosQ, +b: PosQ) -> Q.eq(Q.of_posq(PosQ.add(a, b)), Q.add(Q.of_posq(a), Q.of_posq(b))):
  match a b:
    case PosQ{an, ad} PosQ{bn, bd}:
      Q.eq_refl(Q.of_posq(PosQ.add(PosQ{an, ad}, PosQ{bn, bd})))

def PosQ.q_mul(+a: PosQ, +b: PosQ) -> Q.eq(Q.of_posq(PosQ.mul(a, b)), Q.mul(Q.of_posq(a), Q.of_posq(b))):
  match a b:
    case PosQ{an, ad} PosQ{bn, bd}:
      eP = Equal.sym(BNat, BNat.add(BP{Pos.mul(an, bn)}, BZ{}), BP{Pos.mul(an, bn)}, BNat.add_zero_r(BP{Pos.mul(an, bn)}))
      eN = Equal.sym(BNat, BNat.mul(BP{an}, BZ{}), BZ{}, BNat.mul_zero_r(BP{an}))
      eZ = Z.mk_cong(BP{Pos.mul(an, bn)}, BNat.add(BP{Pos.mul(an, bn)}, BZ{}), BZ{}, BNat.add(BNat.mul(BP{an}, BZ{}), BZ{}), eP, Equal.trans(BNat, BZ{}, BNat.mul(BP{an}, BZ{}), BNat.add(BNat.mul(BP{an}, BZ{}), BZ{}), eN, Equal.sym(BNat, BNat.add(BNat.mul(BP{an}, BZ{}), BZ{}), BNat.mul(BP{an}, BZ{}), BNat.add_zero_r(BNat.mul(BP{an}, BZ{})))))
      Z.eq_rw(
        Z.mul_pos(Pos.mul(ad, bd), Z.of_pos(Pos.mul(an, bn))),
        Z.mul_pos(Pos.mul(ad, bd), Z.of_pos(Pos.mul(an, bn))),
        Z.mul_pos(Pos.mul(ad, bd), Z.of_pos(Pos.mul(an, bn))),
        Z.mul_pos(Pos.mul(ad, bd), Z.mul(Z.of_pos(an), Z.of_pos(bn))),
        {==}, Equal.cong(Z, Z, t => Z.mul_pos(Pos.mul(ad, bd), t), Z.of_pos(Pos.mul(an, bn)), Z.mul(Z.of_pos(an), Z.of_pos(bn)), eZ),
        Z.eq_refl(Z.mul_pos(Pos.mul(ad, bd), Z.of_pos(Pos.mul(an, bn)))))

def PosQ.q_div_cancel(+p: PosQ, +q: PosQ) -> Q.eq(Q.mul(Q.of_posq(p), Q.of_posq(PosQ.div(q, p))), Q.of_posq(q)):
  +e3 = PosQ.eq_trans(PosQ.mul(PosQ.inv(p), p), PosQ.mul(p, PosQ.inv(p)), PosQ.one(), PosQ.mul_comm(PosQ.inv(p), p), PosQ.inv_cancel(p))
  e4 = PosQ.le_antisymm(PosQ.mul(q, PosQ.mul(PosQ.inv(p), p)), q,
    PosQ.le_trans(PosQ.mul(q, PosQ.mul(PosQ.inv(p), p)), PosQ.mul(q, PosQ.one()), q,
      PosQ.le_mul_le(q, q, PosQ.mul(PosQ.inv(p), p), PosQ.one(), PosQ.le_refl(q), PosQ.le_of_eq(PosQ.mul(PosQ.inv(p), p), PosQ.one(), e3)),
      PosQ.le_of_eq(PosQ.mul(q, PosQ.one()), q, PosQ.mul_one_r(q))),
    PosQ.le_trans(q, PosQ.mul(q, PosQ.one()), PosQ.mul(q, PosQ.mul(PosQ.inv(p), p)),
      PosQ.le_of_eq(q, PosQ.mul(q, PosQ.one()), PosQ.eq_sym(PosQ.mul(q, PosQ.one()), q, PosQ.mul_one_r(q))),
      PosQ.le_mul_le(q, q, PosQ.one(), PosQ.mul(PosQ.inv(p), p), PosQ.le_refl(q), PosQ.le_of_eq(PosQ.one(), PosQ.mul(PosQ.inv(p), p), PosQ.eq_sym(PosQ.mul(PosQ.inv(p), p), PosQ.one(), e3)))))
  hPos = PosQ.eq_trans(PosQ.mul(p, PosQ.div(q, p)), PosQ.mul(PosQ.div(q, p), p), q,
    PosQ.mul_comm(p, PosQ.div(q, p)),
    PosQ.eq_trans(PosQ.mul(PosQ.div(q, p), p), PosQ.mul(q, PosQ.mul(PosQ.inv(p), p)), q,
      PosQ.mul_assoc(q, PosQ.inv(p), p), e4))
  Q.eq_trans(Q.mul(Q.of_posq(p), Q.of_posq(PosQ.div(q, p))), Q.of_posq(PosQ.mul(p, PosQ.div(q, p))), Q.of_posq(q),
    Q.eq_sym(Q.of_posq(PosQ.mul(p, PosQ.div(q, p))), Q.mul(Q.of_posq(p), Q.of_posq(PosQ.div(q, p))), PosQ.q_mul(p, PosQ.div(q, p))),
    PosQ.q_eq_of_eq(PosQ.mul(p, PosQ.div(q, p)), q, hPos))

def PosQ.eq_of_div_eq_one(+a: PosQ, +b: PosQ, h: PosQ.eq(PosQ.div(a, b), PosQ.one())) -> PosQ.eq(a, b):
  match a b h:
    case PosQ{an, ad} PosQ{bn, bd} h:
      Equal.trans(Pos, Pos.mul(an, bd), Pos.mul(Pos.mul(an, bd), P1{}), Pos.mul(bn, ad),
        Equal.sym(Pos, Pos.mul(Pos.mul(an, bd), P1{}), Pos.mul(an, bd), Pos.mul_one_r(Pos.mul(an, bd))),
        Equal.trans(Pos, Pos.mul(Pos.mul(an, bd), P1{}), Pos.mul(ad, bn), Pos.mul(bn, ad), h, Pos.mul_comm(ad, bn)))

def PosQ.div_cancel_left(+w: PosQ, +p: PosQ, +q: PosQ) -> PosQ.eq(PosQ.div(PosQ.mul(w, p), PosQ.mul(w, q)), PosQ.div(p, q)):
  match w p q:
    case PosQ{wn, wd} PosQ{pn, pd} PosQ{qn, qd}:
      +K = Pos.mul(Pos.mul(wn, wd), Pos.mul(Pos.mul(pn, pd), Pos.mul(qn, qd)))
      eL = Equal.trans(Pos,
        Pos.mul(Pos.mul(Pos.mul(wn, pn), Pos.mul(wd, qd)), Pos.mul(pd, qn)),
        Pos.mul(Pos.mul(Pos.mul(wn, wd), Pos.mul(pn, qd)), Pos.mul(pd, qn)),
        K,
        Equal.cong(Pos, Pos, t => Pos.mul(t, Pos.mul(pd, qn)), Pos.mul(Pos.mul(wn, pn), Pos.mul(wd, qd)), Pos.mul(Pos.mul(wn, wd), Pos.mul(pn, qd)), Pos.mul4(wn, pn, wd, qd)),
        Equal.trans(Pos,
          Pos.mul(Pos.mul(Pos.mul(wn, wd), Pos.mul(pn, qd)), Pos.mul(pd, qn)),
          Pos.mul(Pos.mul(wn, wd), Pos.mul(Pos.mul(pn, qd), Pos.mul(pd, qn))),
          K,
          Pos.mul_assoc(Pos.mul(wn, wd), Pos.mul(pn, qd), Pos.mul(pd, qn)),
          Equal.cong(Pos, Pos, t => Pos.mul(Pos.mul(wn, wd), t), Pos.mul(Pos.mul(pn, qd), Pos.mul(pd, qn)), Pos.mul(Pos.mul(pn, pd), Pos.mul(qn, qd)),
            Equal.trans(Pos, Pos.mul(Pos.mul(pn, qd), Pos.mul(pd, qn)), Pos.mul(Pos.mul(pn, pd), Pos.mul(qd, qn)), Pos.mul(Pos.mul(pn, pd), Pos.mul(qn, qd)),
              Pos.mul4(pn, qd, pd, qn),
              Equal.cong(Pos, Pos, t => Pos.mul(Pos.mul(pn, pd), t), Pos.mul(qd, qn), Pos.mul(qn, qd), Pos.mul_comm(qd, qn))))))
      eR = Equal.trans(Pos,
        Pos.mul(Pos.mul(pn, qd), Pos.mul(Pos.mul(wd, pd), Pos.mul(wn, qn))),
        Pos.mul(Pos.mul(pn, qd), Pos.mul(Pos.mul(wn, wd), Pos.mul(pd, qn))),
        K,
        Equal.cong(Pos, Pos, t => Pos.mul(Pos.mul(pn, qd), t), Pos.mul(Pos.mul(wd, pd), Pos.mul(wn, qn)), Pos.mul(Pos.mul(wn, wd), Pos.mul(pd, qn)),
          Equal.trans(Pos, Pos.mul(Pos.mul(wd, pd), Pos.mul(wn, qn)), Pos.mul(Pos.mul(wd, wn), Pos.mul(pd, qn)), Pos.mul(Pos.mul(wn, wd), Pos.mul(pd, qn)),
            Pos.mul4(wd, pd, wn, qn),
            Equal.cong(Pos, Pos, t => Pos.mul(t, Pos.mul(pd, qn)), Pos.mul(wd, wn), Pos.mul(wn, wd), Pos.mul_comm(wd, wn)))),
        Equal.trans(Pos,
          Pos.mul(Pos.mul(pn, qd), Pos.mul(Pos.mul(wn, wd), Pos.mul(pd, qn))),
          Pos.mul(Pos.mul(Pos.mul(wn, wd), Pos.mul(pd, qn)), Pos.mul(pn, qd)),
          K,
          Pos.mul_comm(Pos.mul(pn, qd), Pos.mul(Pos.mul(wn, wd), Pos.mul(pd, qn))),
          Equal.trans(Pos,
            Pos.mul(Pos.mul(Pos.mul(wn, wd), Pos.mul(pd, qn)), Pos.mul(pn, qd)),
            Pos.mul(Pos.mul(wn, wd), Pos.mul(Pos.mul(pd, qn), Pos.mul(pn, qd))),
            K,
            Pos.mul_assoc(Pos.mul(wn, wd), Pos.mul(pd, qn), Pos.mul(pn, qd)),
            Equal.cong(Pos, Pos, t => Pos.mul(Pos.mul(wn, wd), t), Pos.mul(Pos.mul(pd, qn), Pos.mul(pn, qd)), Pos.mul(Pos.mul(pn, pd), Pos.mul(qn, qd)),
              Equal.trans(Pos, Pos.mul(Pos.mul(pd, qn), Pos.mul(pn, qd)), Pos.mul(Pos.mul(pd, pn), Pos.mul(qn, qd)), Pos.mul(Pos.mul(pn, pd), Pos.mul(qn, qd)),
                Pos.mul4(pd, qn, pn, qd),
                Equal.cong(Pos, Pos, t => Pos.mul(t, Pos.mul(qn, qd)), Pos.mul(pd, pn), Pos.mul(pn, pd), Pos.mul_comm(pd, pn)))))))
      Equal.trans(Pos,
        Pos.mul(Pos.mul(Pos.mul(wn, pn), Pos.mul(wd, qd)), Pos.mul(pd, qn)),
        K,
        Pos.mul(Pos.mul(pn, qd), Pos.mul(Pos.mul(wd, pd), Pos.mul(wn, qn))),
        eL, Equal.sym(Pos, Pos.mul(Pos.mul(pn, qd), Pos.mul(Pos.mul(wd, pd), Pos.mul(wn, qn))), K, eR))

def Q.mul_inv_posq(+p: PosQ) -> Q.eq(Q.mul(Q.of_posq(p), Q.inv_posq(p)), Q.one()):
  Q.eq_trans(Q.mul(Q.of_posq(p), Q.inv_posq(p)), Q.of_posq(PosQ.mul(p, PosQ.inv(p))), Q.one(),
    Q.eq_sym(Q.of_posq(PosQ.mul(p, PosQ.inv(p))), Q.mul(Q.of_posq(p), Q.inv_posq(p)), PosQ.q_mul(p, PosQ.inv(p))),
    PosQ.q_eq_of_eq(PosQ.mul(p, PosQ.inv(p)), PosQ.one(), PosQ.inv_cancel(p)))

def Q.div_posq_cancel_left(+p: PosQ, +x: Q) -> Q.eq(Q.mul(Q.of_posq(p), Q.div_posq(x, p)), x):
  eInv = Q.eq_trans(Q.mul(Q.of_posq(p), Q.inv_posq(p)), Q.of_posq(PosQ.mul(p, PosQ.inv(p))), Q.one(),
    Q.eq_sym(Q.of_posq(PosQ.mul(p, PosQ.inv(p))), Q.mul(Q.of_posq(p), Q.inv_posq(p)), PosQ.q_mul(p, PosQ.inv(p))),
    PosQ.q_eq_of_eq(PosQ.mul(p, PosQ.inv(p)), PosQ.one(), PosQ.inv_cancel(p)))
  Q.eq_trans(Q.mul(Q.of_posq(p), Q.mul(x, Q.inv_posq(p))), Q.mul(Q.mul(x, Q.inv_posq(p)), Q.of_posq(p)), x,
    Q.mul_comm(Q.of_posq(p), Q.mul(x, Q.inv_posq(p))),
    Q.eq_trans(Q.mul(Q.mul(x, Q.inv_posq(p)), Q.of_posq(p)), Q.mul(x, Q.mul(Q.inv_posq(p), Q.of_posq(p))), x,
      Q.mul_assoc(x, Q.inv_posq(p), Q.of_posq(p)),
      Q.eq_trans(Q.mul(x, Q.mul(Q.inv_posq(p), Q.of_posq(p))), Q.mul(x, Q.one()), x,
        Q.mul_congr(x, x, Q.mul(Q.inv_posq(p), Q.of_posq(p)), Q.one(), Q.eq_refl(x),
          Q.eq_trans(Q.mul(Q.inv_posq(p), Q.of_posq(p)), Q.mul(Q.of_posq(p), Q.inv_posq(p)), Q.one(), Q.mul_comm(Q.inv_posq(p), Q.of_posq(p)), eInv)),
        Q.mul_one_r(x))))

def PosQ.inv_div(+p: PosQ, +q: PosQ) -> PosQ.eq(PosQ.inv(PosQ.div(p, q)), PosQ.div(q, p)):
  match p q:
    case PosQ{pn, pd} PosQ{qn, qd}:
      Equal.trans(Pos,
        Pos.mul(Pos.mul(pd, qn), Pos.mul(qd, pn)),
        Pos.mul(Pos.mul(qn, pd), Pos.mul(qd, pn)),
        Pos.mul(Pos.mul(qn, pd), Pos.mul(pn, qd)),
        Equal.cong(Pos, Pos, t => Pos.mul(t, Pos.mul(qd, pn)), Pos.mul(pd, qn), Pos.mul(qn, pd), Pos.mul_comm(pd, qn)),
        Equal.cong(Pos, Pos, t => Pos.mul(Pos.mul(qn, pd), t), Pos.mul(qd, pn), Pos.mul(pn, qd), Pos.mul_comm(qd, pn)))

def Q.div_posq_div_cancel(+dp: Q, +p: PosQ, +q: PosQ) -> Q.eq(Q.div_posq(Q.div_posq(dp, q), PosQ.div(p, q)), Q.div_posq(dp, p)):
  eInvDiv = PosQ.inv_div(p, q)
  s1 = Q.mul_congr(Q.div_posq(dp, q), Q.div_posq(dp, q), Q.inv_posq(PosQ.div(p, q)), Q.mul(Q.of_posq(q), Q.inv_posq(p)),
    Q.eq_refl(Q.div_posq(dp, q)),
    Q.eq_trans(Q.inv_posq(PosQ.div(p, q)), Q.of_posq(PosQ.div(q, p)), Q.mul(Q.of_posq(q), Q.inv_posq(p)),
      PosQ.q_eq_of_eq(PosQ.inv(PosQ.div(p, q)), PosQ.div(q, p), eInvDiv),
      PosQ.q_mul(q, PosQ.inv(p))))
  eQQ = Q.eq_trans(Q.mul(Q.inv_posq(q), Q.of_posq(q)), Q.mul(Q.of_posq(q), Q.inv_posq(q)), Q.one(),
    Q.mul_comm(Q.inv_posq(q), Q.of_posq(q)),
    Q.eq_trans(Q.mul(Q.of_posq(q), Q.inv_posq(q)), Q.of_posq(PosQ.mul(q, PosQ.inv(q))), Q.one(),
      Q.eq_sym(Q.of_posq(PosQ.mul(q, PosQ.inv(q))), Q.mul(Q.of_posq(q), Q.inv_posq(q)), PosQ.q_mul(q, PosQ.inv(q))),
      PosQ.q_eq_of_eq(PosQ.mul(q, PosQ.inv(q)), PosQ.one(), PosQ.inv_cancel(q))))
  s2 = Q.eq_trans(Q.mul(Q.mul(dp, Q.inv_posq(q)), Q.mul(Q.of_posq(q), Q.inv_posq(p))),
    Q.mul(dp, Q.mul(Q.inv_posq(q), Q.mul(Q.of_posq(q), Q.inv_posq(p)))),
    Q.div_posq(dp, p),
    Q.mul_assoc(dp, Q.inv_posq(q), Q.mul(Q.of_posq(q), Q.inv_posq(p))),
    Q.mul_congr(dp, dp, Q.mul(Q.inv_posq(q), Q.mul(Q.of_posq(q), Q.inv_posq(p))), Q.inv_posq(p),
      Q.eq_refl(dp),
      Q.eq_trans(Q.mul(Q.inv_posq(q), Q.mul(Q.of_posq(q), Q.inv_posq(p))),
        Q.mul(Q.mul(Q.inv_posq(q), Q.of_posq(q)), Q.inv_posq(p)),
        Q.inv_posq(p),
        Q.eq_sym(Q.mul(Q.mul(Q.inv_posq(q), Q.of_posq(q)), Q.inv_posq(p)), Q.mul(Q.inv_posq(q), Q.mul(Q.of_posq(q), Q.inv_posq(p))), Q.mul_assoc(Q.inv_posq(q), Q.of_posq(q), Q.inv_posq(p))),
        Q.eq_trans(Q.mul(Q.mul(Q.inv_posq(q), Q.of_posq(q)), Q.inv_posq(p)), Q.mul(Q.one(), Q.inv_posq(p)), Q.inv_posq(p),
          Q.mul_congr(Q.mul(Q.inv_posq(q), Q.of_posq(q)), Q.one(), Q.inv_posq(p), Q.inv_posq(p), eQQ, Q.eq_refl(Q.inv_posq(p))),
          Q.mul_one_l(Q.inv_posq(p))))))
  Q.eq_trans(Q.div_posq(Q.div_posq(dp, q), PosQ.div(p, q)), Q.mul(Q.mul(dp, Q.inv_posq(q)), Q.mul(Q.of_posq(q), Q.inv_posq(p))), Q.div_posq(dp, p), s1, s2)

def Q.pos_of_qpos.go(+x: Q, w: PEx<&2, &2, Pos, k => {BNat.add(Z.n(Q.num(x)), BP{k}) == Z.p(Q.num(x)) : BNat}>) -> PEx<&2, &2, PosQ, p => Q.eq(Q.of_posq(p), x)>:
  ExIntro{+k, eDiff} = w
  +xp = Z.p(Q.num(x))
  +xn = Z.n(Q.num(x))
  +xd = Q.den(x)
  eZ = Equal.trans(BNat, BNat.add(BP{k}, xn), BNat.add(xn, BP{k}), BNat.add(xp, BZ{}),
    BNat.add_comm(BP{k}, xn),
    Equal.trans(BNat, BNat.add(xn, BP{k}), xp, BNat.add(xp, BZ{}), eDiff, Equal.sym(BNat, BNat.add(xp, BZ{}), xp, BNat.add_zero_r(xp))))
  ExIntro{PosQ{k, xd}, Z.eq_mul_pos(xd, Z.of_pos(k), Q.num(x), eZ)}

def Q.pos_of_qpos(+x: Q, h: Q.pos(x)) -> PEx<&2, &2, PosQ, p => Q.eq(Q.of_posq(p), x)>:
  Q.pos_of_qpos.go(x, Q.pos_diff(x, h))

# Canonical `Q` Constants, Conditionals, Decidable Comparisons, `abs`, `max`, `min`, `inv`, `div`, `pow`

def Q.six() -> Q: Q.of_pos(Pos.six())
def Q.seven() -> Q: Q.of_pos(Pos.seven())
def Q.eight() -> Q: Q.of_pos(Pos.eight())
def Q.nine() -> Q: Q.of_pos(Pos.nine())
def Q.ten() -> Q: Q.of_pos(Pos.ten())
def Q.twelve() -> Q: Q.of_pos(Pos.twelve())
def Q.third() -> Q: Q{Z.one(), Pos.three()}
def Q.neg_third() -> Q: Q.neg(Q.third())
def Q.two_thirds() -> Q: Q{Z.of_pos(Pos.two()), Pos.three()}
def Q.four_thirds() -> Q: Q{Z.of_pos(Pos.four()), Pos.three()}
def Q.quarter() -> Q: Q{Z.one(), Pos.four()}
def Q.three_quarters() -> Q: Q{Z.of_pos(Pos.three()), Pos.four()}
def Q.nine_fourths() -> Q: Q{Z.of_pos(Pos.nine()), Pos.four()}
def Q.three_halves() -> Q: Q{Z.of_pos(Pos.three()), Pos.two()}
def Q.nine_halves() -> Q: Q{Z.of_pos(Pos.nine()), Pos.two()}
def Q.ninth() -> Q: Q{Z.one(), Pos.nine()}
def Q.four_ninths() -> Q: Q{Z.of_pos(Pos.four()), Pos.nine()}
def Q.sixteenth() -> Q: Q{Z.one(), P0{Pos.eight()}}
def Q.fifteenth() -> Q: Q{Z.one(), Pos.fifteen()}
def Q.neg_fifteenth() -> Q: Q.neg(Q.fifteenth())
def Q.three_sevenths() -> Q: Q{Z.of_pos(Pos.three()), Pos.seven()}

def Q.pos_three() -> Q.pos(Q.three()): Q.lt_of_dec(Q.zero(), Q.three(), {==})
def Q.pos_four() -> Q.pos(Q.four()): Q.lt_of_dec(Q.zero(), Q.four(), {==})
def Q.pos_six() -> Q.pos(Q.six()): Q.lt_of_dec(Q.zero(), Q.six(), {==})
def Q.nonneg_two() -> Q.nonneg(Q.two()): Q.le_of_dec(Q.zero(), Q.two(), {==})
def Q.nonneg_quarter() -> Q.nonneg(Q.quarter()): Q.le_of_dec(Q.zero(), Q.quarter(), {==})

def Q.if(b: Bool, +t: Q, +f: Q) -> Q:
  match b:
    case True{}: t
    case False{}: f

def Q.pick(c: Bool, t: Q, f: Q) -> Q:
  match c:
    case True{}: t
    case False{}: f

def Q.dec_lt(+a: Q, +b: Q) -> Bool:
  Bool.not(Q.dec_le(b, a))

def Q.dec_gt(+a: Q, +b: Q) -> Bool:
  Bool.not(Q.dec_le(a, b))

def Q.is_pos(+a: Q) -> Bool:
  Bool.not(Q.dec_le(a, Q.zero()))

def Q.dec_eq(+a: Q, +b: Q) -> Bool:
  Q{Z{ap, an}, ad} = a
  Q{Z{bp, bn}, bd} = b
  BNat.is_eq(
    BNat.add(BNat.mul(ap, BP{bd}), BNat.mul(bn, BP{ad})),
    BNat.add(BNat.mul(bp, BP{ad}), BNat.mul(an, BP{bd})))

def Q.eq_t3(+a: Q, +b: Q, +c: Q, +d: Q, h1: Q.eq(a, b), h2: Q.eq(b, c), h3: Q.eq(c, d)) -> Q.eq(a, d):
  Q.eq_trans(a, b, d, h1, Q.eq_trans(b, c, d, h2, h3))

def Q.le_mul_left_nonneg(+c: Q, +a: Q, +b: Q, hc: Q.nonneg(c), hab: Q.le(a, b)) -> Q.le(Q.mul(c, a), Q.mul(c, b)):
  Q.le_rw(Q.mul(a, c), Q.mul(c, a), Q.mul(b, c), Q.mul(c, b),
    Q.mul_comm(a, c), Q.mul_comm(b, c), Q.le_mul_nonneg(a, b, c, hab, hc))

def Q.AbsLe(+a: Q, +b: Q) -> Data:
  PAnd<&2, &2, Q.le(Q.neg(b), a), Q.le(a, b)>

def Q.abs(+x: Q) -> Q:
  Q.pick(Q.dec_le(Q.zero(), x), x, Q.neg(x))

def Q.abs_split.go(+x: Q, +b: Bool, h: {Q.dec_le(Q.zero(), x) == b : Bool}) ->
  POr<&2, &2, PAnd<&2, &2, Q.nonneg(x), Q.eq(Q.pick(b, x, Q.neg(x)), x)>,
              PAnd<&2, &2, Q.lt(x, Q.zero()), Q.eq(Q.pick(b, x, Q.neg(x)), Q.neg(x))>>:
  match b h:
    case True{} ht: OrL{AndIntro{Q.le_of_dec(Q.zero(), x, ht), Q.eq_refl(x)}}
    case False{} hf: OrR{AndIntro{Q.lt_of_dec(x, Q.zero(), hf), Q.eq_refl(Q.neg(x))}}

def Q.abs_split(+x: Q) ->
  POr<&2, &2, PAnd<&2, &2, Q.nonneg(x), Q.eq(Q.abs(x), x)>,
              PAnd<&2, &2, Q.lt(x, Q.zero()), Q.eq(Q.abs(x), Q.neg(x))>>:
  Q.abs_split.go(x, Q.dec_le(Q.zero(), x), {==})

def Q.abs_of_nonneg(+x: Q, hx: Q.nonneg(x)) -> Q.eq(Q.abs(x), x):
  Bool.split(d => Q.eq(Q.pick(d, x, Q.neg(x)), x), Q.dec_le(Q.zero(), x),
    +_ => Q.eq_refl(x),
    +hf => Empty.elim(Q.eq(Q.neg(x), x), Q.lt_not_le(x, Q.zero(), Q.lt_of_dec(x, Q.zero(), hf), hx)))

def Q.abs_of_nonpos(+x: Q, hx: Q.le(x, Q.zero())) -> Q.eq(Q.abs(x), Q.neg(x)):
  Bool.split(d => Q.eq(Q.pick(d, x, Q.neg(x)), Q.neg(x)), Q.dec_le(Q.zero(), x),
    +ht => (
      +hz = Q.le_antisymm(x, Q.zero(), hx, Q.le_of_dec(Q.zero(), x, ht))
      Q.eq_trans(x, Q.zero(), Q.neg(x), hz,
        Q.eq_trans(Q.zero(), Q.neg(Q.zero()), Q.neg(x), {==},
          Q.neg_congr(Q.zero(), x, Q.eq_sym(x, Q.zero(), hz))))
    ),
    +_ => Q.eq_refl(Q.neg(x)))

def Q.abs_nonneg(+x: Q) -> Q.nonneg(Q.abs(x)):
  Bool.split(d => Q.nonneg(Q.pick(d, x, Q.neg(x))), Q.dec_le(Q.zero(), x),
    +ht => Q.le_of_dec(Q.zero(), x, ht),
    +hf => Q.le_of_lt(Q.zero(), Q.neg(x), Q.pos_of_neg_lt(x, Q.lt_of_dec(x, Q.zero(), hf))))

def Q.abs_eq_self_or_neg.go(+x: Q,
  s: POr<&2, &2, PAnd<&2, &2, Q.nonneg(x), Q.eq(Q.abs(x), x)>,
                 PAnd<&2, &2, Q.lt(x, Q.zero()), Q.eq(Q.abs(x), Q.neg(x))>>) ->
  POr<&2, &2, Q.eq(Q.abs(x), x), Q.eq(Q.abs(x), Q.neg(x))>:
  match s:
    case OrL{AndIntro{_, heq}}: OrL{heq}
    case OrR{AndIntro{_, heq}}: OrR{heq}

def Q.abs_eq_self_or_neg(+x: Q) -> POr<&2, &2, Q.eq(Q.abs(x), x), Q.eq(Q.abs(x), Q.neg(x))>:
  Q.abs_eq_self_or_neg.go(x, Q.abs_split(x))

def Q.abs_congr(+x: Q, +y: Q, +h: Q.eq(x, y)) -> Q.eq(Q.abs(x), Q.abs(y)):
  Bool.split(d => Q.eq(Q.pick(d, x, Q.neg(x)), Q.abs(y)), Q.dec_le(Q.zero(), x),
    +ht => (
      +hy = Q.le_rw(Q.zero(), Q.zero(), x, y, Q.eq_refl(Q.zero()), h, Q.le_of_dec(Q.zero(), x, ht))
      Q.eq_trans(x, y, Q.abs(y), h, Q.eq_sym(Q.abs(y), y, Q.abs_of_nonneg(y, hy)))
    ),
    +hf => (
      +hy = Q.le_rw(x, y, Q.zero(), Q.zero(), h, Q.eq_refl(Q.zero()), Q.le_of_lt(x, Q.zero(), Q.lt_of_dec(x, Q.zero(), hf)))
      Q.eq_trans(Q.neg(x), Q.neg(y), Q.abs(y), Q.neg_congr(x, y, h), Q.eq_sym(Q.abs(y), Q.neg(y), Q.abs_of_nonpos(y, hy)))
    ))

def Q.abs_scale(+c: Q, +x: Q, +hc: Q.nonneg(c)) -> Q.eq(Q.abs(Q.mul(c, x)), Q.mul(c, Q.abs(x))):
  Bool.split(d => Q.eq(Q.abs(Q.mul(c, x)), Q.mul(c, Q.pick(d, x, Q.neg(x)))), Q.dec_le(Q.zero(), x),
    +ht => Q.abs_of_nonneg(Q.mul(c, x), Q.mul_nonneg(c, x, hc, Q.le_of_dec(Q.zero(), x, ht))),
    +hf => (
      +hcx = Q.le_rw(Q.mul(c, x), Q.mul(c, x), Q.mul(c, Q.zero()), Q.zero(),
        Q.eq_refl(Q.mul(c, x)), Q.mul_zero_r(c),
        Q.le_mul_left_nonneg(c, x, Q.zero(), hc, Q.le_of_lt(x, Q.zero(), Q.lt_of_dec(x, Q.zero(), hf))))
      Q.eq_trans(Q.abs(Q.mul(c, x)), Q.neg(Q.mul(c, x)), Q.mul(c, Q.neg(x)),
        Q.abs_of_nonpos(Q.mul(c, x), hcx), Q.eq_sym(Q.mul(c, Q.neg(x)), Q.neg(Q.mul(c, x)), Q.mul_neg_r(c, x)))
    ))

def Q.le_of_abs_le(+x: Q, +b: Q, h: Q.AbsLe(x, b)) -> Q.le(Q.abs(x), b):
  match h:
    case AndIntro{hlo, hhi}:
      Bool.split(d => Q.le(Q.pick(d, x, Q.neg(x)), b), Q.dec_le(Q.zero(), x),
        +_ => hhi,
        +_ => Q.le_rw(Q.neg(x), Q.neg(x), Q.neg(Q.neg(b)), b,
          Q.eq_refl(Q.neg(x)), Q.neg_neg(b), Q.neg_le_neg(Q.neg(b), x, hlo)))

def Q.abs_le_of_abs_le(+x: Q, +b: Q, +h: Q.le(Q.abs(x), b)) -> Q.AbsLe(x, b):
  Bool.split(d => @+h1: Q.le(Q.pick(d, x, Q.neg(x)), b) -> Q.AbsLe(x, b), Q.dec_le(Q.zero(), x),
    +ht => +h1 => (
      +hx = Q.le_of_dec(Q.zero(), x, ht)
      +hnb = Q.le_rw(Q.neg(b), Q.neg(b), Q.neg(Q.zero()), Q.zero(),
        Q.eq_refl(Q.neg(b)), {==}, Q.neg_le_neg(Q.zero(), b, Q.le_trans(Q.zero(), x, b, hx, h1)))
      AndIntro{Q.le_trans(Q.neg(b), Q.zero(), x, hnb, hx), h1}
    ),
    +hf => +h1 => (
      +hxn = Q.le_of_lt(x, Q.zero(), Q.lt_of_dec(x, Q.zero(), hf))
      +hlo = Q.le_rw(Q.neg(b), Q.neg(b), Q.neg(Q.neg(x)), x,
        Q.eq_refl(Q.neg(b)), Q.neg_neg(x), Q.neg_le_neg(Q.neg(x), b, h1))
      +hpos = Q.le_of_lt(Q.zero(), Q.neg(x), Q.pos_of_neg_lt(x, Q.lt_of_dec(x, Q.zero(), hf)))
      AndIntro{hlo, Q.le_trans(x, Q.zero(), b, hxn, Q.le_trans(Q.zero(), Q.neg(x), b, hpos, h1))}
    ), h)

def Q.max(+a: Q, +b: Q) -> Q:
  Q.pick(Q.dec_le(a, b), b, a)

def Q.max_of_le(+a: Q, +b: Q, hab: Q.le(a, b)) -> Q.eq(Q.max(a, b), b):
  Bool.split(d => Q.eq(Q.pick(d, b, a), b), Q.dec_le(a, b),
    +_ => Q.eq_refl(b),
    +hf => Empty.elim(Q.eq(a, b), Q.lt_not_le(b, a, Q.lt_of_dec(b, a, hf), hab)))

def Q.max_of_ge(+a: Q, +b: Q, hba: Q.le(b, a)) -> Q.eq(Q.max(a, b), a):
  Bool.split(d => Q.eq(Q.pick(d, b, a), a), Q.dec_le(a, b),
    +ht => Q.le_antisymm(b, a, hba, Q.le_of_dec(a, b, ht)),
    +_ => Q.eq_refl(a))

def Q.max_le_l(+a: Q, +b: Q) -> Q.le(a, Q.max(a, b)):
  Bool.split(d => Q.le(a, Q.pick(d, b, a)), Q.dec_le(a, b),
    +ht => Q.le_of_dec(a, b, ht), +_ => Q.le_refl(a))

def Q.max_le_r(+a: Q, +b: Q) -> Q.le(b, Q.max(a, b)):
  Bool.split(d => Q.le(b, Q.pick(d, b, a)), Q.dec_le(a, b),
    +_ => Q.le_refl(b), +hf => Q.le_of_lt(b, a, Q.lt_of_dec(b, a, hf)))

def Q.max_lub(+a: Q, +b: Q, +m: Q, ha: Q.le(a, m), hb: Q.le(b, m)) -> Q.le(Q.max(a, b), m):
  Bool.split(d => Q.le(Q.pick(d, b, a), m), Q.dec_le(a, b), +_ => hb, +_ => ha)

def Q.max_congr(+a: Q, +a2: Q, +b: Q, +b2: Q, +ha: Q.eq(a, a2), +hb: Q.eq(b, b2)) -> Q.eq(Q.max(a, b), Q.max(a2, b2)):
  Bool.split(d => Q.eq(Q.pick(d, b, a), Q.max(a2, b2)), Q.dec_le(a, b),
    +ht => (
      +h2 = Q.le_rw(a, a2, b, b2, ha, hb, Q.le_of_dec(a, b, ht))
      Q.eq_trans(b, b2, Q.max(a2, b2), hb, Q.eq_sym(Q.max(a2, b2), b2, Q.max_of_le(a2, b2, h2)))
    ),
    +hf => (
      +h2 = Q.le_rw(b, b2, a, a2, hb, ha, Q.le_of_lt(b, a, Q.lt_of_dec(b, a, hf)))
      Q.eq_trans(a, a2, Q.max(a2, b2), ha, Q.eq_sym(Q.max(a2, b2), a2, Q.max_of_ge(a2, b2, h2)))
    ))

def Q.max_scale(+c: Q, +a: Q, +b: Q, +hc: Q.nonneg(c)) -> Q.eq(Q.max(Q.mul(c, a), Q.mul(c, b)), Q.mul(c, Q.max(a, b))):
  Bool.split(d => Q.eq(Q.max(Q.mul(c, a), Q.mul(c, b)), Q.mul(c, Q.pick(d, b, a))), Q.dec_le(a, b),
    +ht => Q.max_of_le(Q.mul(c, a), Q.mul(c, b), Q.le_mul_left_nonneg(c, a, b, hc, Q.le_of_dec(a, b, ht))),
    +hf => Q.max_of_ge(Q.mul(c, a), Q.mul(c, b), Q.le_mul_left_nonneg(c, b, a, hc, Q.le_of_lt(b, a, Q.lt_of_dec(b, a, hf)))))

def Q.max_mono(+x1: Q, +x2: Q, +y1: Q, +y2: Q, hx: Q.le(x1, x2), hy: Q.le(y1, y2)) -> Q.le(Q.max(x1, y1), Q.max(x2, y2)):
  Q.max_lub(x1, y1, Q.max(x2, y2),
    Q.le_trans(x1, x2, Q.max(x2, y2), hx, Q.max_le_l(x2, y2)),
    Q.le_trans(y1, y2, Q.max(x2, y2), hy, Q.max_le_r(x2, y2)))

def Q.max_choice.go(+x: Q, +y: Q, b: Bool) ->
  POr<&2, &2, Q.eq(Q.pick(b, y, x), x), Q.eq(Q.pick(b, y, x), y)>:
  match b:
    case True{}: OrR{Q.eq_refl(y)}
    case False{}: OrL{Q.eq_refl(x)}

def Q.max_choice(+x: Q, +y: Q) -> POr<&2, &2, Q.eq(Q.max(x, y), x), Q.eq(Q.max(x, y), y)>:
  Q.max_choice.go(x, y, Q.dec_le(x, y))

def Q.min(+a: Q, +b: Q) -> Q:
  Q.pick(Q.dec_le(a, b), a, b)

def Q.min_le_r.go(+a: Q, +b: Q, c: Bool, hc: {Q.dec_le(a, b) == c : Bool}) -> Q.le(Q.pick(c, a, b), b):
  match c hc:
    case True{} ht: Q.le_of_dec(a, b, ht)
    case False{} _: Q.le_refl(b)

def Q.min_le_r(+a: Q, +b: Q) -> Q.le(Q.min(a, b), b):
  Q.min_le_r.go(a, b, Q.dec_le(a, b), {==})

def Q.min_eq_l.go(+a: Q, +b: Q, hab: Q.le(a, b), c: Bool, hc: {Q.dec_le(a, b) == c : Bool}) -> Q.eq(Q.pick(c, a, b), a):
  match c hc:
    case True{} _: Q.eq_refl(a)
    case False{} hf: Empty.elim(Q.eq(b, a), Q.lt_not_le(b, a, Q.lt_of_dec(b, a, hf), hab))

def Q.min_eq_l(+a: Q, +b: Q, hab: Q.le(a, b)) -> Q.eq(Q.min(a, b), a):
  Q.min_eq_l.go(a, b, hab, Q.dec_le(a, b), {==})

def Q.min_gt.go(+c: Q, +a: Q, +b: Q, ha: Q.lt(c, a), hb: Q.lt(c, b), fl: Bool) -> Q.lt(c, Q.pick(fl, a, b)):
  match fl:
    case True{}: ha
    case False{}: hb

def Q.min_gt(+c: Q, +a: Q, +b: Q, ha: Q.lt(c, a), hb: Q.lt(c, b)) -> Q.lt(c, Q.min(a, b)):
  Q.min_gt.go(c, a, b, ha, hb, Q.dec_le(a, b))

def Z.is_canonical(z: Z) -> Type:
  match z:
    case Z{BP{_}, BP{_}}: Empty
    case _: Unit

def Z.norm_pos_canonical(+p: Pos, +n: Pos, w: Pos.CmpContWitness<EQ{}, p, n>) -> Z.is_canonical(Z.norm.pos(p, n, w)):
  match w:
    case CCLT{ExIntro{_, _}, _}: Unit{}
    case CCEQ{_, _}: Unit{}
    case CCGT{ExIntro{_, _}, _}: Unit{}

def Z.norm_canonical(+z: Z) -> Z.is_canonical(Z.norm(z)):
  match z:
    case Z{BZ{}, _}: Unit{}
    case Z{BP{_}, BZ{}}: Unit{}
    case Z{BP{p}, BP{n}}: Z.norm_pos_canonical(p, n, Pos.cmp_cont_witness(p, n, EQ{}))

def Q.inv_z(z: Z, d: Pos) -> Q:
  match z:
    case Z{BP{p}, BZ{}}: Q{Z.of_pos(d), p}
    case Z{BZ{}, BP{n}}: Q{Z{BZ{}, BP{d}}, n}
    case _: Q.zero()

def Q.inv(+x: Q) -> Q:
  match x:
    case Q{num, den}: Q.inv_z(Z.norm(num), den)

def Q.div(+a: Q, +b: Q) -> Q:
  Q.mul(a, Q.inv(b))

def Q.neg_bnat_nonpos(+n: BNat, +d: Pos) -> Q.le(Q{Z{BZ{}, n}, d}, Q.zero()):
  ExIntro{BNat.mul(n, BP{P1{}}), {==}}

def Q.inv_z_spec(+z: Z, +d: Pos, hcan: Z.is_canonical(z), hpos: Q.pos(Q{z, d})) ->
  PAnd<&2, &2, Q.pos(Q.inv_z(z, d)), Q.eq(Q.mul(Q{z, d}, Q.inv_z(z, d)), Q.one())>:
  match z hcan hpos:
    case Z{BP{p}, BZ{}} _ _:
      AndIntro{PosQ.q_pos(PosQ{d, p}), Q.mul_inv_posq(PosQ{p, d})}
    case Z{BZ{}, BZ{}} _ hp:
      Empty.elim(PAnd<&2, &2, Q.pos(Q.zero()), Q.eq(Q.mul(Q{Z{BZ{}, BZ{}}, d}, Q.zero()), Q.one())>,
        Q.lt_not_le(Q.zero(), Q{Z{BZ{}, BZ{}}, d}, hp, Q.neg_bnat_nonpos(BZ{}, d)))
    case Z{BZ{}, BP{n}} _ hp:
      Empty.elim(PAnd<&2, &2, Q.pos(Q{Z{BZ{}, BP{d}}, n}), Q.eq(Q.mul(Q{Z{BZ{}, BP{n}}, d}, Q{Z{BZ{}, BP{d}}, n}), Q.one())>,
        Q.lt_not_le(Q.zero(), Q{Z{BZ{}, BP{n}}, d}, hp, Q.neg_bnat_nonpos(BP{n}, d)))
    case Z{BP{p}, BP{n}} he _:
      Empty.elim(PAnd<&2, &2, Q.pos(Q.zero()), Q.eq(Q.mul(Q{Z{BP{p}, BP{n}}, d}, Q.zero()), Q.one())>, he)

def Q.inv_spec(+x: Q, +hx: Q.pos(x)) -> PAnd<&2, &2, Q.pos(Q.inv(x)), Q.eq(Q.mul(x, Q.inv(x)), Q.one())>:
  match x hx:
    case Q{num, den} hx:
      +zn = Z.norm(num)
      +heq = Z.eq_mul_pos(den, zn, num, Z.norm_eq(num))
      +hp = Q.lt_rw(Q.zero(), Q.zero(), Q{num, den}, Q{zn, den},
        Q.eq_refl(Q.zero()), Q.eq_sym(Q{zn, den}, Q{num, den}, heq), hx)
      +sp = Q.inv_z_spec(zn, den, Z.norm_canonical(num), hp)
      AndIntro{PAnd.fst(&2, &2, Q.pos(Q.inv_z(zn, den)), Q.eq(Q.mul(Q{zn, den}, Q.inv_z(zn, den)), Q.one()), sp),
        Q.eq_trans(Q.mul(Q{num, den}, Q.inv_z(zn, den)), Q.mul(Q{zn, den}, Q.inv_z(zn, den)), Q.one(),
          Q.mul_congr(Q{num, den}, Q{zn, den}, Q.inv_z(zn, den), Q.inv_z(zn, den),
            Q.eq_sym(Q{zn, den}, Q{num, den}, heq), Q.eq_refl(Q.inv_z(zn, den))),
          PAnd.snd(&2, &2, Q.pos(Q.inv_z(zn, den)), Q.eq(Q.mul(Q{zn, den}, Q.inv_z(zn, den)), Q.one()), sp))}

def Q.inv_pos(+x: Q, +hx: Q.pos(x)) -> Q.pos(Q.inv(x)):
  PAnd.fst(&2, &2, Q.pos(Q.inv(x)), Q.eq(Q.mul(x, Q.inv(x)), Q.one()), Q.inv_spec(x, hx))

def Q.inv_mul_inv(+x: Q, +hx: Q.pos(x)) -> Q.eq(Q.mul(x, Q.inv(x)), Q.one()):
  PAnd.snd(&2, &2, Q.pos(Q.inv(x)), Q.eq(Q.mul(x, Q.inv(x)), Q.one()), Q.inv_spec(x, hx))

def Q.mul_inv(+x: Q, +hx: Q.pos(x)) -> Q.eq(Q.mul(x, Q.inv(x)), Q.one()):
  Q.inv_mul_inv(x, hx)

def Q.div_pos(+a: Q, +b: Q, +ha: Q.pos(a), +hb: Q.pos(b)) -> Q.pos(Q.div(a, b)):
  Q.pos_mul_pos(a, Q.inv(b), ha, Q.inv_pos(b, hb))

def Q.div_nonneg(+a: Q, +b: Q, +ha: Q.nonneg(a), +hb: Q.pos(b)) -> Q.nonneg(Q.div(a, b)):
  Q.mul_nonneg(a, Q.inv(b), ha, Q.le_of_lt(Q.zero(), Q.inv(b), Q.inv_pos(b, hb)))

def Q.mul_div_cancel(+a: Q, +b: Q, +hb: Q.pos(b)) -> Q.eq(Q.mul(b, Q.div(a, b)), a):
  +ib = Q.inv(b)
  +hswap = Q.eq_trans(
    Q.mul(b, Q.mul(a, ib)),
    Q.mul(Q.mul(b, a), ib),
    Q.mul(a, Q.mul(b, ib)),
    Q.eq_sym(Q.mul(Q.mul(b, a), ib), Q.mul(b, Q.mul(a, ib)), Q.mul_assoc(b, a, ib)),
    Q.eq_trans(
      Q.mul(Q.mul(b, a), ib),
      Q.mul(Q.mul(a, b), ib),
      Q.mul(a, Q.mul(b, ib)),
      Q.mul_congr(Q.mul(b, a), Q.mul(a, b), ib, ib, Q.mul_comm(b, a), Q.eq_refl(ib)),
      Q.mul_assoc(a, b, ib)))
  Q.eq_trans(Q.mul(b, Q.mul(a, ib)), Q.mul(a, Q.mul(b, ib)), a,
    hswap,
    Q.eq_trans(Q.mul(a, Q.mul(b, ib)), Q.mul(a, Q.one()), a,
      Q.mul_congr(a, a, Q.mul(b, ib), Q.one(), Q.eq_refl(a), Q.inv_mul_inv(b, hb)),
      Q.mul_one_r(a)))

def Q.mul_pos_cancel_l(+p: Q, +a: Q, +b: Q, +hp: Q.pos(p), +h: Q.eq(Q.mul(p, a), Q.mul(p, b))) -> Q.eq(a, b):
  Q.le_antisymm(a, b,
    Q.le_mul_pos_cancel_left(p, a, b, hp, Q.le_of_eq(Q.mul(p, a), Q.mul(p, b), h)),
    Q.le_mul_pos_cancel_left(p, b, a, hp, Q.le_of_eq(Q.mul(p, b), Q.mul(p, a), Q.eq_sym(Q.mul(p, a), Q.mul(p, b), h))))

def Q.div_eq_of_mul(+a: Q, +b: Q, +x: Q, +hb: Q.pos(b), +hmul: Q.eq(Q.mul(b, x), a)) -> Q.eq(Q.div(a, b), x):
  Q.mul_pos_cancel_l(b, Q.div(a, b), x, hb,
    Q.eq_trans(Q.mul(b, Q.div(a, b)), a, Q.mul(b, x), Q.mul_div_cancel(a, b, hb), Q.eq_sym(Q.mul(b, x), a, hmul)))

def Q.pow(+x: Q, k: Nat) -> Q:
  match k:
    case 0n: Q.one()
    case 1n+k1: Q.mul(x, Q.pow(x, k1))

def Q.pow_nonneg(+r: Q, +hr: Q.nonneg(r), +k: Nat) -> Q.nonneg(Q.pow(r, k)):
  match k:
    case 0n: Q.nonneg_one()
    case 1n+m: Q.mul_nonneg(r, Q.pow(r, m), hr, Q.pow_nonneg(r, hr, m))

def Q.pow_mono(+r: Q, +s: Q, +hr: Q.nonneg(r), +hrs: Q.le(r, s), +k: Nat) -> Q.le(Q.pow(r, k), Q.pow(s, k)):
  match k:
    case 0n: Q.le_refl(Q.one())
    case 1n+m:
      hs = Q.le_trans(Q.zero(), r, s, hr, hrs)
      h1 = Q.le_mul_nonneg(r, s, Q.pow(r, m), hrs, Q.pow_nonneg(r, hr, m))
      h2 = Q.le_mul_nonneg(Q.pow(r, m), Q.pow(s, m), s, Q.pow_mono(r, s, hr, hrs, m), hs)
      h2_comm = Q.le_rw(Q.mul(Q.pow(r, m), s), Q.mul(s, Q.pow(r, m)), Q.mul(Q.pow(s, m), s), Q.mul(s, Q.pow(s, m)),
        Q.mul_comm(Q.pow(r, m), s), Q.mul_comm(Q.pow(s, m), s), h2)
      Q.le_trans(Q.mul(r, Q.pow(r, m)), Q.mul(s, Q.pow(r, m)), Q.mul(s, Q.pow(s, m)), h1, h2_comm)

# Complex Rationals (`CQ`)

type CQ is Data:
  CQ{re: Q, im: Q}

def CQ.re(s: CQ) -> Q:
  CQ{re, _} = s
  re

def CQ.im(s: CQ) -> Q:
  CQ{_, im} = s
  im

def CQ.one_sub(s: CQ) -> CQ:
  CQ{re, im} = s
  CQ{Q.sub(Q.one(), re), Q.neg(im)}

def Q.lt_half_imp_one_sub_gt_half(+r: Q, h: Q.lt(r, Q.half())) -> Q.lt(Q.half(), Q.sub(Q.one(), r)):
  hPos = Q.pos_sub_of_lt(r, Q.half(), h)
  e1 = Q.sub_congr(Q.one(), Q.add(Q.half(), Q.half()), r, r, Q.eq_sym(Q.add(Q.half(), Q.half()), Q.one(), Q.half_add_half()), Q.eq_refl(r))
  e2 = Q.eq_trans(Q.sub(Q.one(), r), Q.sub(Q.add(Q.half(), Q.half()), r), Q.add(Q.half(), Q.sub(Q.half(), r)), e1, Q.add_assoc(Q.half(), Q.half(), Q.neg(r)))
  e3 = Q.eq_trans(Q.sub(Q.sub(Q.one(), r), Q.half()), Q.sub(Q.add(Q.half(), Q.sub(Q.half(), r)), Q.half()), Q.sub(Q.half(), r),
    Q.sub_congr(Q.sub(Q.one(), r), Q.add(Q.half(), Q.sub(Q.half(), r)), Q.half(), Q.half(), e2, Q.eq_refl(Q.half())),
    Q.eq_trans(Q.sub(Q.add(Q.half(), Q.sub(Q.half(), r)), Q.half()), Q.sub(Q.add(Q.sub(Q.half(), r), Q.half()), Q.half()), Q.sub(Q.half(), r),
      Q.sub_congr(Q.add(Q.half(), Q.sub(Q.half(), r)), Q.add(Q.sub(Q.half(), r), Q.half()), Q.half(), Q.half(), Q.add_comm(Q.half(), Q.sub(Q.half(), r)), Q.eq_refl(Q.half())),
      Q.add_sub_cancel(Q.sub(Q.half(), r), Q.half())))
  hPos2 = Q.lt_rw(Q.zero(), Q.zero(), Q.sub(Q.half(), r), Q.sub(Q.sub(Q.one(), r), Q.half()), Q.eq_refl(Q.zero()), Q.eq_sym(Q.sub(Q.sub(Q.one(), r), Q.half()), Q.sub(Q.half(), r), e3), hPos)
  Q.lt_of_pos_sub(Q.half(), Q.sub(Q.one(), r), hPos2)

# ----------------------------------------------------------------------------
# 7. 4D Hurwitz Quaternions (`HQ`)
# ----------------------------------------------------------------------------

type HQ is Data:
  HQ{w: Q, x: Q, y: Q, z: Q}

def HQ.w(q: HQ) -> Q:
  HQ{w, _, _, _} = q
  w

def HQ.x(q: HQ) -> Q:
  HQ{_, x, _, _} = q
  x

def HQ.y(q: HQ) -> Q:
  HQ{_, _, y, _} = q
  y

def HQ.z(q: HQ) -> Q:
  HQ{_, _, _, z} = q
  z

def HQ.zero() -> HQ: HQ{Q.zero(), Q.zero(), Q.zero(), Q.zero()}
def HQ.one() -> HQ: HQ{Q.one(), Q.zero(), Q.zero(), Q.zero()}
def HQ.i() -> HQ: HQ{Q.zero(), Q.one(), Q.zero(), Q.zero()}
def HQ.j() -> HQ: HQ{Q.zero(), Q.zero(), Q.one(), Q.zero()}
def HQ.k() -> HQ: HQ{Q.zero(), Q.zero(), Q.zero(), Q.one()}

def HQ.add(a: HQ, b: HQ) -> HQ:
  HQ{aw, ax, ay, az} = a
  HQ{bw, bx, by, bz} = b
  HQ{Q.add(aw, bw), Q.add(ax, bx), Q.add(ay, by), Q.add(az, bz)}

def HQ.neg(q: HQ) -> HQ:
  HQ{w, x, y, z} = q
  HQ{Q.neg(w), Q.neg(x), Q.neg(y), Q.neg(z)}

def HQ.sub(a: HQ, b: HQ) -> HQ:
  HQ{aw, ax, ay, az} = a
  HQ{bw, bx, by, bz} = b
  HQ{Q.sub(aw, bw), Q.sub(ax, bx), Q.sub(ay, by), Q.sub(az, bz)}

def HQ.scale(+s: Q, q: HQ) -> HQ:
  HQ{w, x, y, z} = q
  HQ{Q.mul(s, w), Q.mul(s, x), Q.mul(s, y), Q.mul(s, z)}

def HQ.conj(q: HQ) -> HQ:
  HQ{w, x, y, z} = q
  HQ{w, Q.neg(x), Q.neg(y), Q.neg(z)}

def HQ.mul(+a: HQ, +b: HQ) -> HQ:
  HQ{aw, ax, ay, az} = a
  HQ{bw, bx, by, bz} = b
  HQ{
    Q.sub(Q.sub(Q.sub(Q.mul(aw, bw), Q.mul(ax, bx)), Q.mul(ay, by)), Q.mul(az, bz)),
    Q.sub(Q.add(Q.add(Q.mul(aw, bx), Q.mul(ax, bw)), Q.mul(ay, bz)), Q.mul(az, by)),
    Q.add(Q.sub(Q.add(Q.mul(aw, by), Q.mul(ay, bw)), Q.mul(ax, bz)), Q.mul(az, bx)),
    Q.sub(Q.add(Q.add(Q.mul(aw, bz), Q.mul(az, bw)), Q.mul(ax, by)), Q.mul(ay, bx))
  }

def HQ.comm(+a: HQ, +b: HQ) -> HQ:
  HQ.sub(HQ.mul(a, b), HQ.mul(b, a))

def HQ.dot3(a: HQ, b: HQ) -> Q:
  HQ{_, ax, ay, az} = a
  HQ{_, bx, by, bz} = b
  Q.add(Q.mul(ax, bx), Q.add(Q.mul(ay, by), Q.mul(az, bz)))

def HQ.norm_sq(+q: HQ) -> Q:
  HQ{w, x, y, z} = q
  Q.add(Q.add(Q.sq(w), Q.sq(x)), Q.add(Q.sq(y), Q.sq(z)))

def HQ.wilson(q: HQ) -> Q:
  Q.sub(Q.one(), HQ.w(q))

def HQ.eq(+a: HQ, +b: HQ) -> Data:
  PAnd<&2, &2, Q.eq(HQ.w(a), HQ.w(b)),
  PAnd<&2, &2, Q.eq(HQ.x(a), HQ.x(b)),
  PAnd<&2, &2, Q.eq(HQ.y(a), HQ.y(b)),
               Q.eq(HQ.z(a), HQ.z(b))>>>

def HQ.is_unit(+u: HQ) -> Data:
  Q.eq(HQ.norm_sq(u), Q.one())

def HQ.is_pure(+q: HQ) -> Data:
  Q.eq(HQ.w(q), Q.zero())

def HQ.eq_w(+a: HQ, +b: HQ, h: HQ.eq(a, b)) -> Q.eq(HQ.w(a), HQ.w(b)):
  AndIntro{hw, _} = h
  hw

def HQ.eq_x(+a: HQ, +b: HQ, h: HQ.eq(a, b)) -> Q.eq(HQ.x(a), HQ.x(b)):
  AndIntro{_, AndIntro{hx, _}} = h
  hx

def HQ.eq_y(+a: HQ, +b: HQ, h: HQ.eq(a, b)) -> Q.eq(HQ.y(a), HQ.y(b)):
  AndIntro{_, AndIntro{_, AndIntro{hy, _}}} = h
  hy

def HQ.eq_z(+a: HQ, +b: HQ, h: HQ.eq(a, b)) -> Q.eq(HQ.z(a), HQ.z(b)):
  AndIntro{_, AndIntro{_, AndIntro{_, hz}}} = h
  hz

def HQ.eq_refl(+q: HQ) -> HQ.eq(q, q):
  AndIntro{Q.eq_refl(HQ.w(q)), AndIntro{Q.eq_refl(HQ.x(q)), AndIntro{Q.eq_refl(HQ.y(q)), Q.eq_refl(HQ.z(q))}}}

def HQ.eq_sym(+a: HQ, +b: HQ, h: HQ.eq(a, b)) -> HQ.eq(b, a):
  AndIntro{hw, AndIntro{hx, AndIntro{hy, hz}}} = h
  AndIntro{
    Q.eq_sym(HQ.w(a), HQ.w(b), hw),
    AndIntro{
      Q.eq_sym(HQ.x(a), HQ.x(b), hx),
      AndIntro{
        Q.eq_sym(HQ.y(a), HQ.y(b), hy),
        Q.eq_sym(HQ.z(a), HQ.z(b), hz)}}}

def HQ.eq_trans(+a: HQ, +b: HQ, +c: HQ, h1: HQ.eq(a, b), h2: HQ.eq(b, c)) -> HQ.eq(a, c):
  AndIntro{hw1, AndIntro{hx1, AndIntro{hy1, hz1}}} = h1
  AndIntro{hw2, AndIntro{hx2, AndIntro{hy2, hz2}}} = h2
  AndIntro{
    Q.eq_trans(HQ.w(a), HQ.w(b), HQ.w(c), hw1, hw2),
    AndIntro{
      Q.eq_trans(HQ.x(a), HQ.x(b), HQ.x(c), hx1, hx2),
      AndIntro{
        Q.eq_trans(HQ.y(a), HQ.y(b), HQ.y(c), hy1, hy2),
        Q.eq_trans(HQ.z(a), HQ.z(b), HQ.z(c), hz1, hz2)}}}

# ----------------------------------------------------------------------------
# 8. Universal Governing Law of Time (`Governed`, `erased`, `Equilibrium`, `Flow`, ...)
# ----------------------------------------------------------------------------

type Governed<-A: Data> is Type:
  Governed{
    phi: A -> Q,
    phi_nonneg: @a: A -> Q.nonneg(phi(a)),
    eq: A -> A -> Data,
    eq_of_id: @a: A -> @b: A -> {a == b : A} -> eq(a, b),
    eq_sym: @a: A -> @b: A -> eq(a, b) -> eq(b, a),
    eq_trans: @a: A -> @b: A -> @c: A -> eq(a, b) -> eq(b, c) -> eq(a, c),
    eq_imp_phi: @a: A -> @b: A -> eq(a, b) -> Q.eq(phi(a), phi(b))
  }

def Governed.phi(-A: Data, g: Governed<A>, a: A) -> Q:
  Governed{phi, _, _, _, _, _, _} = g
  phi(a)

def Governed.phi_nonneg(-A: Data, g: Governed<A>, +a: A) -> Q.nonneg(Governed.phi(A, g, a)):
  Governed{_, phi_nonneg, _, _, _, _, _} = g
  phi_nonneg(a)

def Governed.eq(-A: Data, g: Governed<A>, a: A, b: A) -> Data:
  Governed{_, _, eq, _, _, _, _} = g
  eq(a, b)

def Governed.eq_of_id(-A: Data, g: Governed<A>, +a: A, +b: A, h: {a == b : A}) -> Governed.eq(A, g, a, b):
  Governed{_, _, _, eq_of_id, _, _, _} = g
  eq_of_id(a, b, h)

def Governed.eq_sym(-A: Data, g: Governed<A>, +a: A, +b: A, h: Governed.eq(A, g, a, b)) -> Governed.eq(A, g, b, a):
  Governed{_, _, _, _, eq_sym, _, _} = g
  eq_sym(a, b, h)

def Governed.eq_trans(-A: Data, g: Governed<A>, +a: A, +b: A, +c: A, h1: Governed.eq(A, g, a, b), h2: Governed.eq(A, g, b, c)) -> Governed.eq(A, g, a, c):
  Governed{_, _, _, _, _, eq_trans, _} = g
  eq_trans(a, b, c, h1, h2)

def Governed.eq_imp_phi(-A: Data, g: Governed<A>, +a: A, +b: A, h: Governed.eq(A, g, a, b)) -> Q.eq(Governed.phi(A, g, a), Governed.phi(A, g, b)):
  Governed{_, _, _, _, _, _, eq_imp_phi} = g
  eq_imp_phi(a, b, h)

def erased(~A: Data, ~G: Governed<A>, +before: A, +after: A) -> Q:
  Q.sub(Governed.phi(A, G, before), Governed.phi(A, G, after))

def Equilibrium(~A: Data, ~G: Governed<A>, +a: A, +b: A) -> Data:
  Governed.eq(A, G, a, b)

def Flow(~A: Data, ~G: Governed<A>, +a: A, +b: A) -> Data:
  Q.nonneg(erased(~A, ~G, b, a))

def OppFlow(~A: Data, ~G: Governed<A>, +a: A, +b: A) -> Data:
  Flow(~A, ~G, b, a)

def StrictFlow(~A: Data, ~G: Governed<A>, +a: A, +b: A) -> Data:
  Q.pos(erased(~A, ~G, b, a))

def StrictOppFlow(~A: Data, ~G: Governed<A>, +a: A, +b: A) -> Data:
  StrictFlow(~A, ~G, b, a)

def NoFlow(~A: Data, ~G: Governed<A>, +a: A, +b: A) -> Type:
  Not(Flow(~A, ~G, a, b))

def NoOppFlow(~A: Data, ~G: Governed<A>, +a: A, +b: A) -> Type:
  Not(Flow(~A, ~G, b, a))

def Apart(~A: Data, ~G: Governed<A>, +a: A, +b: A) -> Type:
  Not(Equilibrium(~A, ~G, a, b))

def equilibrium_of_id(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: {a == b : A}) -> Equilibrium(~A, ~G, a, b):
  Governed.eq_of_id(A, G, a, b, h)

def equilibrium_refl(~A: Data, ~G: Governed<A>, +a: A) -> Equilibrium(~A, ~G, a, a):
  Governed.eq_of_id(A, G, a, a, {==})

def equilibrium_imp_zero_erasure(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: Equilibrium(~A, ~G, a, b)) -> Q.eq(erased(~A, ~G, b, a), Q.zero()):
  +pa = Governed.phi(A, G, a)
  +pb = Governed.phi(A, G, b)
  Q.eq_trans(Q.sub(pb, pa), Q.sub(pa, pa), Q.zero(),
    Q.sub_congr(pb, pa, pa, pa, Q.eq_sym(pa, pb, Governed.eq_imp_phi(A, G, a, b, h)), Q.eq_refl(pa)),
    Q.add_neg_self(pa))

def flow_of_eq(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: Equilibrium(~A, ~G, a, b)) -> Flow(~A, ~G, a, b):
  Q.nonneg_sub_of_le(Governed.phi(A, G, a), Governed.phi(A, G, b),
    Q.le_of_eq(Governed.phi(A, G, a), Governed.phi(A, G, b), Governed.eq_imp_phi(A, G, a, b, h)))

def flow_refl_law(~A: Data, ~G: Governed<A>, +a: A) -> Flow(~A, ~G, a, a):
  Q.nonneg_sub_of_le(Governed.phi(A, G, a), Governed.phi(A, G, a), Q.le_refl(Governed.phi(A, G, a)))

def flow_trans_law(~A: Data, ~G: Governed<A>, +a: A, +b: A, +c: A, h1: Flow(~A, ~G, a, b), h2: Flow(~A, ~G, b, c)) -> Flow(~A, ~G, a, c):
  Q.nonneg_sub_of_le(Governed.phi(A, G, a), Governed.phi(A, G, c),
    Q.le_trans(Governed.phi(A, G, a), Governed.phi(A, G, b), Governed.phi(A, G, c),
      Q.le_of_nonneg_sub(Governed.phi(A, G, a), Governed.phi(A, G, b), h1),
      Q.le_of_nonneg_sub(Governed.phi(A, G, b), Governed.phi(A, G, c), h2)))

def flow_of_phi_dec(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: {Q.dec_le(Governed.phi(A, G, a), Governed.phi(A, G, b)) == True{} : Bool}) -> Flow(~A, ~G, a, b):
  Q.nonneg_sub_of_le(Governed.phi(A, G, a), Governed.phi(A, G, b), Q.le_of_dec(Governed.phi(A, G, a), Governed.phi(A, G, b), h))

def opp_flow_of_flow(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: Flow(~A, ~G, b, a)) -> OppFlow(~A, ~G, a, b):
  h

def strict_flow_of_phi_dec(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: {Q.dec_le(Governed.phi(A, G, b), Governed.phi(A, G, a)) == False{} : Bool}) -> StrictFlow(~A, ~G, a, b):
  Q.pos_sub_of_lt(Governed.phi(A, G, a), Governed.phi(A, G, b), Q.lt_of_dec(Governed.phi(A, G, a), Governed.phi(A, G, b), h))

def strict_opp_flow_of_strict_flow(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: StrictFlow(~A, ~G, b, a)) -> StrictOppFlow(~A, ~G, a, b):
  h

def no_flow_of_phi_dec(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: {Q.dec_le(Governed.phi(A, G, a), Governed.phi(A, G, b)) == False{} : Bool}) -> NoFlow(~A, ~G, a, b):
  hFlow => Q.lt_not_le(Governed.phi(A, G, b), Governed.phi(A, G, a),
    Q.lt_of_dec(Governed.phi(A, G, b), Governed.phi(A, G, a), h),
    Q.le_of_nonneg_sub(Governed.phi(A, G, a), Governed.phi(A, G, b), hFlow))

def no_opp_flow_of_no_flow(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: NoFlow(~A, ~G, b, a)) -> NoOppFlow(~A, ~G, a, b):
  h

def apart_of_no_flow_left(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: NoFlow(~A, ~G, a, b)) -> Apart(~A, ~G, a, b):
  hEq => h(flow_of_eq(~A, ~G, a, b, hEq))

def apart_of_no_flow_right(~A: Data, ~G: Governed<A>, +a: A, +b: A, h: NoFlow(~A, ~G, b, a)) -> Apart(~A, ~G, a, b):
  hEq => h(flow_of_eq(~A, ~G, b, a, Governed.eq_sym(A, G, a, b, hEq)))
