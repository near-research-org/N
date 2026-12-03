import Base

# ============================================================================
# Theory of N — Compile-Time Algebraic & Inequality Certificate Solver
# (`n/solver.bend`)
#
# 100% pure Bend 2 (`Base` only), ALL `is Data`, ZERO `@unsafe`, ZERO `?TODO`.
# Provides:
#   1. Exact reduced rational arithmetic (`Rat`) + Bend `B.Q` code emitter
#   2. Sparse multivariate polynomials (`SPoly`) & expressions (`SExpr`)
#   3. Exact rational linear algebra (functional RREF + Bland's-rule Simplex)
#   4. Ideal membership / cofactor solver (`solve_eq_cofactors`)
#   5. Farkas / Positivstellensatz certificate finder with product-monomial
#      lifting and SOS square synthesis (`solve_le_farkas`, `solve_lt_farkas`,
#      `solve_refute`)
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Generic `Data`-Kinded Helpers
# ----------------------------------------------------------------------------

type Pair2<-A: Data, -B: Data> is Data:
  Pair2{fst: A, snd: B}

def Pair2.fst(-A: Data, -B: Data, p: Pair2<A, B>) -> A:
  match p:
    case Pair2{a, _}:
      a

def Pair2.snd(-A: Data, -B: Data, p: Pair2<A, B>) -> B:
  match p:
    case Pair2{_, b}:
      b

type Triple2<-A: Data, -B: Data, -C: Data> is Data:
  Triple2{a: A, b: B, c: C}

def Bool.eq(a: Bool, b: Bool) -> Bool:
  Bool.not(Bool.xor(a, b))

def Bool.pick2(-A: Data, c: Bool, a: A, b: A) -> A:
  match c:
    case True{}:
      a
    case False{}:
      b

def Cmp.pick2(-A: Data, c: Cmp, lt: A, eq: A, gt: A) -> A:
  match c:
    case LT{}:
      lt
    case EQ{}:
      eq
    case GT{}:
      gt

def Nat.is_zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def Nat.gcd.go(fuel: Nat, +a: Nat, +b: Nat) -> Nat:
  match fuel b:
    case 0n _:
      a
    case 1n+g 0n:
      a
    case 1n+g 1n+bp:
      Nat.gcd.go(g, 1n+bp, Nat.mod(a, 1n+bp))

def Nat.gcd(+a: Nat, +b: Nat) -> Nat:
  Nat.gcd.go(200n, a, b)

def List2.get_default(-A: Data, xs: List<&2, A>, idx: Nat, d: A) -> A:
  match xs idx:
    case Nil{} _:
      d
    case h <> _ 0n:
      h
    case _ <> t 1n+p:
      List2.get_default(A, t, p, d)

def List2.set(-A: Data, xs: List<&2, A>, idx: Nat, v: A) -> List<&2, A>:
  match xs idx:
    case Nil{} _:
      Nil{}
    case _ <> t 0n:
      v <> t
    case h <> t 1n+p:
      h <> List2.set(A, t, p, v)

def List2.contains_u32(+x: U32, xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case h <> t:
      Bool.or(U32.is_eq(x, h), List2.contains_u32(x, t))

def List2.insert_u32_uniq.if(+x: U32, +h: U32, t: List<&2, U32>, rest: List<&2, U32>, c: Cmp) -> List<&2, U32>:
  match c:
    case LT{}:
      x <> (h <> t)
    case EQ{}:
      h <> t
    case GT{}:
      h <> rest

def List2.insert_u32_uniq(+x: U32, xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      x <> Nil{}
    case +h <> +t:
      List2.insert_u32_uniq.if(x, h, t, List2.insert_u32_uniq(x, t), U32.cmp(x, h))

# ----------------------------------------------------------------------------
# 1. Compile-Time Exact Reduced Rational Arithmetic (`Rat`)
# ----------------------------------------------------------------------------

type Rat is Data:
  Rat{num: Nat, neg: Bool, den: Nat}

def Rat.zero() -> Rat:
  Rat{0n, False{}, 1n}

def Rat.one() -> Rat:
  Rat{1n, False{}, 1n}

def Rat.of_nat(n: Nat) -> Rat:
  Rat{n, False{}, 1n}

def Rat.of_u32(x: U32) -> Rat:
  Rat{U32.to_nat(x), False{}, 1n}

def Rat.mk.reduce(+num: Nat, neg: Bool, +den: Nat, +g: Nat) -> Rat:
  match g:
    case 0n:
      Rat.zero()
    case 1n+_:
      Rat{Nat.div(num, g), neg, Nat.div(den, g)}

def Rat.mk(+num: Nat, neg: Bool, +den: Nat) -> Rat:
  match num den:
    case 0n _:
      Rat.zero()
    case _ 0n:
      Rat.zero()
    case 1n+np 1n+dp:
      +n = {1n+np : Nat}
      +d = {1n+dp : Nat}
      Rat.mk.reduce(n, neg, d, Nat.gcd(n, d))

def Rat.neg(r: Rat) -> Rat:
  match r:
    case Rat{0n, _, _}:
      Rat.zero()
    case Rat{1n+p, neg, d}:
      Rat{1n+p, Bool.not(neg), d}

def Rat.abs(r: Rat) -> Rat:
  match r:
    case Rat{0n, _, _}:
      Rat.zero()
    case Rat{1n+p, _, d}:
      Rat{1n+p, False{}, d}

def Rat.is_zero(r: Rat) -> Bool:
  match r:
    case Rat{0n, _, _}:
      True{}
    case Rat{1n+_, _, _}:
      False{}

def Rat.is_pos(r: Rat) -> Bool:
  match r:
    case Rat{0n, _, _}:
      False{}
    case Rat{1n+_, False{}, _}:
      True{}
    case Rat{1n+_, True{}, _}:
      False{}

def Rat.is_neg(r: Rat) -> Bool:
  match r:
    case Rat{0n, _, _}:
      False{}
    case Rat{1n+_, True{}, _}:
      True{}
    case Rat{1n+_, False{}, _}:
      False{}

def Rat.is_nonneg(r: Rat) -> Bool:
  match r:
    case Rat{0n, _, _}:
      True{}
    case Rat{1n+_, False{}, _}:
      True{}
    case Rat{1n+_, True{}, _}:
      False{}

def Rat.is_eq(a: Rat, b: Rat) -> Bool:
  Rat{an, aneg, ad} = a
  Rat{bn, bneg, bd} = b
  Bool.and(Nat.is_eq(an, bn), Bool.and(Bool.eq(aneg, bneg), Nat.is_eq(ad, bd)))

def Rat.add.opp(+t1: Nat, aneg: Bool, +t2: Nat, bneg: Bool, +d: Nat, c: Cmp) -> Rat:
  match c:
    case EQ{}:
      Rat.zero()
    case GT{}:
      Rat.mk(Nat.sub(t1, t2), aneg, d)
    case LT{}:
      Rat.mk(Nat.sub(t2, t1), bneg, d)

def Rat.add.sign(+t1: Nat, aneg: Bool, +t2: Nat, bneg: Bool, +d: Nat, same: Bool) -> Rat:
  match same:
    case True{}:
      Rat.mk(Nat.add(t1, t2), aneg, d)
    case False{}:
      Rat.add.opp(t1, aneg, t2, bneg, d, Nat.cmp(t1, t2))

def Rat.add.go(+an: Nat, +aneg: Bool, +ad: Nat, +bn: Nat, +bneg: Bool, +bd: Nat, +g: Nat) -> Rat:
  +ad1 = Nat.div(ad, g)
  +bd1 = Nat.div(bd, g)
  +t1 = Nat.mul(an, bd1)
  +t2 = Nat.mul(bn, ad1)
  +d = Nat.mul(ad1, bd)
  Rat.add.sign(t1, aneg, t2, bneg, d, Bool.eq(aneg, bneg))

def Rat.add(+a: Rat, +b: Rat) -> Rat:
  match a b:
    case Rat{0n, _, _} _:
      b
    case _ Rat{0n, _, _}:
      a
    case Rat{an, aneg, ad} Rat{bn, bneg, bd}:
      Rat.add.go(an, aneg, ad, bn, bneg, bd, Nat.gcd(ad, bd))

def Rat.sub(+a: Rat, +b: Rat) -> Rat:
  Rat.add(a, Rat.neg(b))

def Rat.mul(+a: Rat, +b: Rat) -> Rat:
  match a b:
    case Rat{0n, _, _} _:
      Rat.zero()
    case _ Rat{0n, _, _}:
      Rat.zero()
    case Rat{an, aneg, ad} Rat{bn, bneg, bd}:
      +g1 = Nat.gcd(an, bd)
      +g2 = Nat.gcd(bn, ad)
      +n = Nat.mul(Nat.div(an, g1), Nat.div(bn, g2))
      +d = Nat.mul(Nat.div(ad, g2), Nat.div(bd, g1))
      Rat{n, Bool.xor(aneg, bneg), d}

def Rat.inv(r: Rat) -> Rat:
  match r:
    case Rat{0n, _, _}:
      Rat.zero()
    case Rat{1n+p, neg, d}:
      Rat{d, neg, 1n+p}

def Rat.div(+a: Rat, +b: Rat) -> Rat:
  Rat.mul(a, Rat.inv(b))

def Rat.cmp.mag(+an: Nat, +ad: Nat, +bn: Nat, +bd: Nat, neg: Bool) -> Cmp:
  match neg:
    case False{}:
      Nat.cmp(Nat.mul(an, bd), Nat.mul(bn, ad))
    case True{}:
      Cmp.pick2(Cmp, Nat.cmp(Nat.mul(an, bd), Nat.mul(bn, ad)), GT{}, EQ{}, LT{})

def Rat.cmp(+a: Rat, +b: Rat) -> Cmp:
  match a b:
    case Rat{0n, _, _} Rat{0n, _, _}:
      EQ{}
    case Rat{0n, _, _} Rat{1n+_, False{}, _}:
      LT{}
    case Rat{0n, _, _} Rat{1n+_, True{}, _}:
      GT{}
    case Rat{1n+_, False{}, _} Rat{0n, _, _}:
      GT{}
    case Rat{1n+_, True{}, _} Rat{0n, _, _}:
      LT{}
    case Rat{an, False{}, ad} Rat{bn, True{}, bd}:
      GT{}
    case Rat{an, True{}, ad} Rat{bn, False{}, bd}:
      LT{}
    case Rat{an, False{}, ad} Rat{bn, False{}, bd}:
      Rat.cmp.mag(an, ad, bn, bd, False{})
    case Rat{an, True{}, ad} Rat{bn, True{}, bd}:
      Rat.cmp.mag(an, ad, bn, bd, True{})

def Rat.is_lt(+a: Rat, +b: Rat) -> Bool:
  Cmp.is_lt(Rat.cmp(a, b))

def Rat.is_le(+a: Rat, +b: Rat) -> Bool:
  Cmp.is_le(Rat.cmp(a, b))

def Rat.is_gt(+a: Rat, +b: Rat) -> Bool:
  Cmp.is_gt(Rat.cmp(a, b))

def Rat.is_ge(+a: Rat, +b: Rat) -> Bool:
  Cmp.is_ge(Rat.cmp(a, b))

def Rat.show.den(+num: Nat, +den: Nat) -> String:
  match den:
    case 1n:
      Nat.show(num)
    case _:
      Nat.show(num) ++ "/" ++ Nat.show(den)

def Rat.show(r: Rat) -> String:
  match r:
    case Rat{0n, _, _}:
      "0"
    case Rat{n, False{}, d}:
      Rat.show.den(n, d)
    case Rat{n, True{}, d}:
      "-" ++ Rat.show.den(n, d)

def Nat.show_bend_pos.go(fuel: Nat, +n: Nat) -> String:
  match fuel n:
    case 0n _:
      "B.P1{}"
    case 1n+_ 0n:
      "B.P1{}"
    case 1n+_ 1n:
      "B.P1{}"
    case 1n+g 1n+_:
      +q = Nat.div(n, 2n)
      +r = Nat.mod(n, 2n)
      +sub = Nat.show_bend_pos.go(g, q)
      Bool.pick2(String, Nat.is_zero(r),
        "B.P0{" ++ sub ++ "}",
        "B.PI{" ++ sub ++ "}")

def Nat.show_bend_pos(+n: Nat) -> String:
  Nat.show_bend_pos.go(64n, n)

def Rat.show_bend.pos(+num: Nat, +den: Nat) -> String:
  match num den:
    case 0n _:
      "B.Q.zero()"
    case 1n 1n:
      "B.Q.one()"
    case 1n 2n:
      "B.Q.half()"
    case _ 1n:
      "B.Q.of_pos(" ++ Nat.show_bend_pos(num) ++ ")"
    case _ _:
      "B.Q{B.Z.of_pos(" ++ Nat.show_bend_pos(num) ++ "), " ++ Nat.show_bend_pos(den) ++ "}"

def Rat.show_bend(r: Rat) -> String:
  match r:
    case Rat{0n, _, _}:
      "B.Q.zero()"
    case Rat{n, False{}, d}:
      Rat.show_bend.pos(n, d)
    case Rat{n, True{}, d}:
      "B.Q.neg(" ++ Rat.show_bend.pos(n, d) ++ ")"

# ----------------------------------------------------------------------------
# 2. Sparse Multivariate Polynomials (`SPoly`) & Expressions (`SExpr`)
# ----------------------------------------------------------------------------

type SExpr is Data:
  SC{r: Rat}
  SV{id: U32}
  SAdd{a: SExpr, b: SExpr}
  SSub{a: SExpr, b: SExpr}
  SNeg{a: SExpr}
  SMul{a: SExpr, b: SExpr}

type STerm is Data:
  STerm{c: Rat, m: List<&2, U32>}

def SMono() -> Data:
  List<&2, U32>

def SPoly() -> Data:
  List<&2, STerm>

def SMono.one() -> List<&2, U32>:
  Nil{}

def SMono.var(id: U32) -> List<&2, U32>:
  id <> Nil{}

def SMono.deg(m: List<&2, U32>) -> Nat:
  List.length(&2, U32, m)

def SMono.lex_cmp.step(c: Cmp, rest: Cmp) -> Cmp:
  match c:
    case LT{}:
      LT{}
    case GT{}:
      GT{}
    case EQ{}:
      rest

def SMono.lex_cmp(m1: List<&2, U32>, m2: List<&2, U32>) -> Cmp:
  match m1 m2:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{_, _}:
      LT{}
    case Con{_, _} Nil{}:
      GT{}
    case h1 <> t1 h2 <> t2:
      SMono.lex_cmp.step(U32.cmp(h1, h2), SMono.lex_cmp(t1, t2))

# Graded lexicographic (grlex) ordering: lower degree < higher degree, ties by lex.
def SMono.cmp.deg(m1: List<&2, U32>, m2: List<&2, U32>, dc: Cmp) -> Cmp:
  match dc:
    case LT{}:
      LT{}
    case GT{}:
      GT{}
    case EQ{}:
      SMono.lex_cmp(m1, m2)

def SMono.cmp(+m1: List<&2, U32>, +m2: List<&2, U32>) -> Cmp:
  SMono.cmp.deg(m1, m2, Nat.cmp(SMono.deg(m1), SMono.deg(m2)))

def SMono.is_eq(+m1: List<&2, U32>, +m2: List<&2, U32>) -> Bool:
  Cmp.is_eq(SMono.cmp(m1, m2))

def SMono.insert.step(+v: U32, +h: U32, t: List<&2, U32>, rest: List<&2, U32>, le: Bool) -> List<&2, U32>:
  match le:
    case True{}:
      v <> (h <> t)
    case False{}:
      h <> rest

def SMono.insert(+v: U32, m: List<&2, U32>) -> List<&2, U32>:
  match m:
    case Nil{}:
      v <> Nil{}
    case +h <> +t:
      SMono.insert.step(v, h, t, SMono.insert(v, t), U32.is_le(v, h))

def SMono.mul(m1: List<&2, U32>, m2: List<&2, U32>) -> List<&2, U32>:
  match m1:
    case Nil{}:
      m2
    case h <> t:
      SMono.insert(h, SMono.mul(t, m2))

type MonoDivStep is Data:
  MDDone{res: Maybe<&2, List<&2, U32>>}
  MDCont{m1: List<&2, U32>, m2: List<&2, U32>, acc: List<&2, U32>}

def SMono.div.cmp(+h1: U32, t1: List<&2, U32>, +h2: U32, t2: List<&2, U32>, acc: List<&2, U32>, c: Cmp) -> MonoDivStep:
  match c:
    case LT{}:
      MDCont{t1, h2 <> t2, h1 <> acc}
    case EQ{}:
      MDCont{t1, t2, acc}
    case GT{}:
      MDDone{None{}}

def SMono.div.step(m1: List<&2, U32>, m2: List<&2, U32>, acc: List<&2, U32>) -> MonoDivStep:
  match m1 m2:
    case m1 Nil{}:
      MDDone{Some{List.append(&2, U32, List.reverse(&2, U32, acc), m1)}}
    case Nil{} Con{_, _}:
      MDDone{None{}}
    case +h1 <> t1 +h2 <> t2:
      SMono.div.cmp(h1, t1, h2, t2, acc, U32.cmp(h1, h2))

def SMono.div.go(fuel: Nat, st: MonoDivStep) -> Maybe<&2, List<&2, U32>>:
  match fuel st:
    case 0n _:
      None{}
    case 1n+_ MDDone{res}:
      res
    case 1n+g MDCont{m1, m2, acc}:
      SMono.div.go(g, SMono.div.step(m1, m2, acc))

def SMono.div(+m1: List<&2, U32>, +m2: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  +fuel = Nat.add(1n, Nat.add(SMono.deg(m1), SMono.deg(m2)))
  SMono.div.go(fuel, MDCont{m1, m2, Nil{}})

type MonoLcmStep is Data:
  MLDone{res: List<&2, U32>}
  MLCont{m1: List<&2, U32>, m2: List<&2, U32>, acc: List<&2, U32>}

def SMono.lcm.cmp(+h1: U32, t1: List<&2, U32>, +h2: U32, t2: List<&2, U32>, acc: List<&2, U32>, c: Cmp) -> MonoLcmStep:
  match c:
    case LT{}:
      MLCont{t1, h2 <> t2, h1 <> acc}
    case EQ{}:
      MLCont{t1, t2, h1 <> acc}
    case GT{}:
      MLCont{h1 <> t1, t2, h2 <> acc}

def SMono.lcm.step(m1: List<&2, U32>, m2: List<&2, U32>, acc: List<&2, U32>) -> MonoLcmStep:
  match m1 m2:
    case m1 Nil{}:
      MLDone{List.append(&2, U32, List.reverse(&2, U32, acc), m1)}
    case Nil{} m2:
      MLDone{List.append(&2, U32, List.reverse(&2, U32, acc), m2)}
    case +h1 <> t1 +h2 <> t2:
      SMono.lcm.cmp(h1, t1, h2, t2, acc, U32.cmp(h1, h2))

def SMono.lcm.go(fuel: Nat, st: MonoLcmStep) -> List<&2, U32>:
  match fuel st:
    case 0n _:
      Nil{}
    case 1n+_ MLDone{res}:
      res
    case 1n+g MLCont{m1, m2, acc}:
      SMono.lcm.go(g, SMono.lcm.step(m1, m2, acc))

def SMono.lcm(+m1: List<&2, U32>, +m2: List<&2, U32>) -> List<&2, U32>:
  +fuel = Nat.add(1n, Nat.add(SMono.deg(m1), SMono.deg(m2)))
  SMono.lcm.go(fuel, MLCont{m1, m2, Nil{}})

def SMono.to_sexpr.go(m: List<&2, U32>, acc: SExpr) -> SExpr:
  match m:
    case Nil{}:
      acc
    case h <> t:
      SMono.to_sexpr.go(t, SMul{acc, SV{h}})

def SMono.to_sexpr(m: List<&2, U32>) -> SExpr:
  match m:
    case Nil{}:
      SC{Rat.one()}
    case h <> t:
      SMono.to_sexpr.go(t, SV{h})

# Canonical `SPoly`: `List<&2, STerm>` sorted DESCENDING by `SMono.cmp`, zero terms dropped!
# Head term is always the leading grlex term `LT(p)`.

def SPoly.zero() -> List<&2, STerm>:
  Nil{}

def SPoly.is_zero(p: List<&2, STerm>) -> Bool:
  match p:
    case Nil{}:
      True{}
    case _ <> _:
      False{}

def SPoly.const(+r: Rat) -> List<&2, STerm>:
  match r:
    case Rat{0n, _, _}:
      Nil{}
    case _:
      STerm{r, Nil{}} <> Nil{}

def SPoly.var(id: U32) -> List<&2, STerm>:
  STerm{Rat.one(), id <> Nil{}} <> Nil{}

def SPoly.term(+c: Rat, m: List<&2, U32>) -> List<&2, STerm>:
  match c:
    case Rat{0n, _, _}:
      Nil{}
    case _:
      STerm{c, m} <> Nil{}

def SPoly.neg(p: List<&2, STerm>) -> List<&2, STerm>:
  match p:
    case Nil{}:
      Nil{}
    case STerm{c, m} <> t:
      STerm{Rat.neg(c), m} <> SPoly.neg(t)

def SPoly.scale.go(+r: Rat, p: List<&2, STerm>) -> List<&2, STerm>:
  match p:
    case Nil{}:
      Nil{}
    case STerm{c, m} <> t:
      STerm{Rat.mul(r, c), m} <> SPoly.scale.go(r, t)

def SPoly.scale(+r: Rat, p: List<&2, STerm>) -> List<&2, STerm>:
  match r:
    case Rat{0n, _, _}:
      Nil{}
    case _:
      SPoly.scale.go(r, p)

def SPoly.mul_term(+r: Rat, +m: List<&2, U32>, p: List<&2, STerm>) -> List<&2, STerm>:
  match r:
    case Rat{0n, _, _}:
      Nil{}
    case _:
      match p:
        case Nil{}:
          Nil{}
        case STerm{c, pm} <> t:
          STerm{Rat.mul(r, c), SMono.mul(m, pm)} <> SPoly.mul_term(r, m, t)

type PolyAddStep is Data:
  PADone{res: List<&2, STerm>}
  PACont{p1: List<&2, STerm>, p2: List<&2, STerm>, acc: List<&2, STerm>}

def SPoly.add.eq(+c: Rat, m: List<&2, U32>, r1: List<&2, STerm>, r2: List<&2, STerm>, acc: List<&2, STerm>, is_z: Bool) -> PolyAddStep:
  match is_z:
    case True{}:
      PACont{r1, r2, acc}
    case False{}:
      PACont{r1, r2, STerm{c, m} <> acc}

def SPoly.add.cmp(+c1: Rat, +m1: List<&2, U32>, r1: List<&2, STerm>, +c2: Rat, +m2: List<&2, U32>, r2: List<&2, STerm>, acc: List<&2, STerm>, cmp: Cmp) -> PolyAddStep:
  match cmp:
    case GT{}:
      PACont{r1, STerm{c2, m2} <> r2, STerm{c1, m1} <> acc}
    case LT{}:
      PACont{STerm{c1, m1} <> r1, r2, STerm{c2, m2} <> acc}
    case EQ{}:
      +s = Rat.add(c1, c2)
      SPoly.add.eq(s, m1, r1, r2, acc, Rat.is_zero(s))

def SPoly.add.step(p1: List<&2, STerm>, p2: List<&2, STerm>, acc: List<&2, STerm>) -> PolyAddStep:
  match p1 p2:
    case p1 Nil{}:
      PADone{List.append(&2, STerm, List.reverse(&2, STerm, acc), p1)}
    case Nil{} p2:
      PADone{List.append(&2, STerm, List.reverse(&2, STerm, acc), p2)}
    case STerm{+c1, +m1} <> r1 STerm{+c2, +m2} <> r2:
      SPoly.add.cmp(c1, m1, r1, c2, m2, r2, acc, SMono.cmp(m1, m2))

def SPoly.add.go(fuel: Nat, st: PolyAddStep) -> List<&2, STerm>:
  match fuel st:
    case 0n _:
      Nil{}
    case 1n+_ PADone{res}:
      res
    case 1n+g PACont{p1, p2, acc}:
      SPoly.add.go(g, SPoly.add.step(p1, p2, acc))

def SPoly.add(+p1: List<&2, STerm>, +p2: List<&2, STerm>) -> List<&2, STerm>:
  +fuel = Nat.add(1n, Nat.add(List.length(&2, STerm, p1), List.length(&2, STerm, p2)))
  SPoly.add.go(fuel, PACont{p1, p2, Nil{}})

def SPoly.sub(+p1: List<&2, STerm>, +p2: List<&2, STerm>) -> List<&2, STerm>:
  SPoly.add(p1, SPoly.neg(p2))

# Note: `SPoly.mul_term` preserves descending grlex order because grlex is a
# monomial order (`m1 > m2 => m*m1 > m*m2`)! So `SPoly.mul` stays exact!
def SPoly.mul(p1: List<&2, STerm>, +p2: List<&2, STerm>) -> List<&2, STerm>:
  match p1:
    case Nil{}:
      Nil{}
    case STerm{c, m} <> t:
      SPoly.add(SPoly.mul_term(c, m, p2), SPoly.mul(t, p2))

def SPoly.norm(e: SExpr) -> List<&2, STerm>:
  match e:
    case SC{r}:
      SPoly.const(r)
    case SV{id}:
      SPoly.var(id)
    case SAdd{a, b}:
      SPoly.add(SPoly.norm(a), SPoly.norm(b))
    case SSub{a, b}:
      SPoly.sub(SPoly.norm(a), SPoly.norm(b))
    case SNeg{a}:
      SPoly.neg(SPoly.norm(a))
    case SMul{a, b}:
      SPoly.mul(SPoly.norm(a), SPoly.norm(b))

def SPoly.is_eq(+p1: List<&2, STerm>, +p2: List<&2, STerm>) -> Bool:
  SPoly.is_zero(SPoly.sub(p1, p2))

def SPoly.coeff(+p: List<&2, STerm>, +target_m: List<&2, U32>) -> Rat:
  match p:
    case Nil{}:
      Rat.zero()
    case STerm{c, m} <> t:
      Bool.pick2(Rat, SMono.is_eq(m, target_m), c, SPoly.coeff(t, target_m))

def SPoly.deg(p: List<&2, STerm>) -> Nat:
  match p:
    case Nil{}:
      0n
    case STerm{_, m} <> _:
      SMono.deg(m)

def STerm.to_sexpr(+c: Rat, +m: List<&2, U32>) -> SExpr:
  match m:
    case Nil{}:
      SC{c}
    case _ <> _:
      Bool.pick2(SExpr, Rat.is_eq(c, Rat.one()),
        SMono.to_sexpr(m),
        Bool.pick2(SExpr, Rat.is_eq(c, Rat.neg(Rat.one())),
          SNeg{SMono.to_sexpr(m)},
          SMul{SC{c}, SMono.to_sexpr(m)}))

def SPoly.to_sexpr.go(p: List<&2, STerm>, acc: SExpr) -> SExpr:
  match p:
    case Nil{}:
      acc
    case STerm{c, m} <> t:
      SPoly.to_sexpr.go(t, SAdd{acc, STerm.to_sexpr(c, m)})

def SPoly.to_sexpr(p: List<&2, STerm>) -> SExpr:
  match p:
    case Nil{}:
      SC{Rat.zero()}
    case STerm{c, m} <> t:
      SPoly.to_sexpr.go(t, STerm.to_sexpr(c, m))

def SPoly.vars.mono(m: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match m:
    case Nil{}:
      acc
    case h <> t:
      SPoly.vars.mono(t, List2.insert_u32_uniq(h, acc))

def SPoly.vars.go(p: List<&2, STerm>, acc: List<&2, U32>) -> List<&2, U32>:
  match p:
    case Nil{}:
      acc
    case STerm{_, m} <> t:
      SPoly.vars.go(t, SPoly.vars.mono(m, acc))

def SPoly.vars(p: List<&2, STerm>) -> List<&2, U32>:
  SPoly.vars.go(p, Nil{})

def SPoly.vars_many(ps: List<&2, List<&2, STerm>>, acc: List<&2, U32>) -> List<&2, U32>:
  match ps:
    case Nil{}:
      acc
    case h <> t:
      SPoly.vars_many(t, SPoly.vars.go(h, acc))

# ----------------------------------------------------------------------------
# 3. Exact Rational Linear Algebra (RREF Gaussian Elimination & Simplex)
# ----------------------------------------------------------------------------

def SPoly.lincomb(ps: List<&2, List<&2, STerm>>, ws: List<&2, Rat>) -> List<&2, STerm>:
  match ps ws:
    case Nil{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case p <> pt w <> wt:
      SPoly.add(SPoly.scale(w, p), SPoly.lincomb(pt, wt))

def SPoly.poly_lincomb(ps: List<&2, List<&2, STerm>>, cs: List<&2, List<&2, STerm>>) -> List<&2, STerm>:
  match ps cs:
    case Nil{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case p <> pt c <> ct:
      SPoly.add(SPoly.mul(c, p), SPoly.poly_lincomb(pt, ct))

def SPoly.sexpr_lincomb(ps: List<&2, List<&2, STerm>>, cs: List<&2, SExpr>) -> List<&2, STerm>:
  match ps cs:
    case Nil{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case p <> pt c <> ct:
      SPoly.add(SPoly.mul(SPoly.norm(c), p), SPoly.sexpr_lincomb(pt, ct))

def MonoSet.insert.if(+m: List<&2, U32>, +h: List<&2, U32>, t: List<&2, List<&2, U32>>, rest: List<&2, List<&2, U32>>, c: Cmp) -> List<&2, List<&2, U32>>:
  match c:
    case GT{}:
      m <> (h <> t)
    case EQ{}:
      h <> t
    case LT{}:
      h <> rest

def MonoSet.insert(+m: List<&2, U32>, ms: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match ms:
    case Nil{}:
      m <> Nil{}
    case +h <> +t:
      MonoSet.insert.if(m, h, t, MonoSet.insert(m, t), SMono.cmp(m, h))

def MonoSet.add_poly(p: List<&2, STerm>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match p:
    case Nil{}:
      acc
    case STerm{_, m} <> t:
      MonoSet.add_poly(t, MonoSet.insert(m, acc))

def MonoSet.add_polys(ps: List<&2, List<&2, STerm>>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match ps:
    case Nil{}:
      acc
    case p <> t:
      MonoSet.add_polys(t, MonoSet.add_poly(p, acc))

def Row.zeros(n: Nat) -> List<&2, Rat>:
  List.replicate(Rat, n, Rat.zero())

def Row.get(row: List<&2, Rat>, col: Nat) -> Rat:
  List2.get_default(Rat, row, col, Rat.zero())

def Row.scale(+s: Rat, row: List<&2, Rat>) -> List<&2, Rat>:
  match row:
    case Nil{}:
      Nil{}
    case h <> t:
      Rat.mul(s, h) <> Row.scale(s, t)

def Row.neg(row: List<&2, Rat>) -> List<&2, Rat>:
  match row:
    case Nil{}:
      Nil{}
    case h <> t:
      Rat.neg(h) <> Row.neg(t)

def Row.add(r1: List<&2, Rat>, r2: List<&2, Rat>) -> List<&2, Rat>:
  match r1 r2:
    case Nil{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case a <> at b <> bt:
      Rat.add(a, b) <> Row.add(at, bt)

def Row.elim.go(+factor: Rat, row_r: List<&2, Rat>, row_p: List<&2, Rat>) -> List<&2, Rat>:
  match row_r row_p:
    case Nil{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case a <> at b <> bt:
      Rat.sub(a, Rat.mul(factor, b)) <> Row.elim.go(factor, at, bt)

def Row.elim(+factor: Rat, row_r: List<&2, Rat>, row_p: List<&2, Rat>) -> List<&2, Rat>:
  match factor:
    case Rat{0n, _, _}:
      row_r
    case _:
      Row.elim.go(factor, row_r, row_p)

def Row.all_nonneg(row: List<&2, Rat>) -> Bool:
  match row:
    case Nil{}:
      True{}
    case h <> t:
      Bool.and(Rat.is_nonneg(h), Row.all_nonneg(t))

def Row.has_strict_pos(xs: List<&2, Rat>, strict: List<&2, Bool>) -> Bool:
  match xs strict:
    case Nil{} _:
      False{}
    case _ Nil{}:
      False{}
    case x <> xt s <> st:
      Bool.or(Bool.and(s, Rat.is_pos(x)), Row.has_strict_pos(xt, st))

# --- 3a. Functional RREF Gaussian Elimination (`rref_solve`) ---

type RrefDoneRow is Data:
  RrefDoneRow{col: Nat, row: List<&2, Rat>}

def Rref.build_row(+mono: List<&2, U32>, ps: List<&2, List<&2, STerm>>, +rhs: Rat) -> List<&2, Rat>:
  match ps:
    case Nil{}:
      rhs <> Nil{}
    case p <> pt:
      SPoly.coeff(p, mono) <> Rref.build_row(mono, pt, rhs)

def Rref.build_mat(monos: List<&2, List<&2, U32>>, +ps: List<&2, List<&2, STerm>>, +target: List<&2, STerm>) -> List<&2, List<&2, Rat>>:
  match monos:
    case Nil{}:
      Nil{}
    case +m <> mt:
      Rref.build_row(m, ps, SPoly.coeff(target, m)) <> Rref.build_mat(mt, ps, target)

def Rref.pick_pivot.if(+h: List<&2, Rat>, t: List<&2, List<&2, Rat>>, +col: Nat, skipped: List<&2, List<&2, Rat>>, is_z: Bool, rec: Maybe<&2, Pair2<List<&2, Rat>, List<&2, List<&2, Rat>>>>) -> Maybe<&2, Pair2<List<&2, Rat>, List<&2, List<&2, Rat>>>>:
  match is_z:
    case False{}:
      Some{Pair2{h, List.append(&2, List<&2, Rat>, List.reverse(&2, List<&2, Rat>, skipped), t)}}
    case True{}:
      rec

def Rref.pick_pivot(rows: List<&2, List<&2, Rat>>, +col: Nat, +skipped: List<&2, List<&2, Rat>>) -> Maybe<&2, Pair2<List<&2, Rat>, List<&2, List<&2, Rat>>>>:
  match rows:
    case Nil{}:
      None{}
    case +h <> +t:
      Rref.pick_pivot.if(h, t, col, skipped, Rat.is_zero(Row.get(h, col)), Rref.pick_pivot(t, col, h <> skipped))

def Rref.elim_rows(rows: List<&2, List<&2, Rat>>, +piv: List<&2, Rat>, +col: Nat) -> List<&2, List<&2, Rat>>:
  match rows:
    case Nil{}:
      Nil{}
    case +r <> rt:
      Row.elim(Row.get(r, col), r, piv) <> Rref.elim_rows(rt, piv, col)

def Rref.elim_done(done: List<&2, RrefDoneRow>, +piv: List<&2, Rat>, +col: Nat) -> List<&2, RrefDoneRow>:
  match done:
    case Nil{}:
      Nil{}
    case RrefDoneRow{dc, +dr} <> dt:
      RrefDoneRow{dc, Row.elim(Row.get(dr, col), dr, piv)} <> Rref.elim_done(dt, piv, col)

def Rref.todo_consistent(rows: List<&2, List<&2, Rat>>, +n: Nat) -> Bool:
  match rows:
    case Nil{}:
      True{}
    case r <> rt:
      Bool.and(Rat.is_zero(Row.get(r, n)), Rref.todo_consistent(rt, n))

def Rref.fill_sol(done: List<&2, RrefDoneRow>, +n: Nat, xs: List<&2, Rat>) -> List<&2, Rat>:
  match done:
    case Nil{}:
      xs
    case RrefDoneRow{dc, dr} <> dt:
      Rref.fill_sol(dt, n, List2.set(Rat, xs, dc, Row.get(dr, n)))

def Rref.finish(done: List<&2, RrefDoneRow>, todo: List<&2, List<&2, Rat>>, +n: Nat) -> Maybe<&2, List<&2, Rat>>:
  Bool.pick2(Maybe<&2, List<&2, Rat>>,
    Rref.todo_consistent(todo, n),
    Some{Rref.fill_sol(done, n, Row.zeros(n))},
    None{})

type RrefStep is Data:
  RrefNext{done: List<&2, RrefDoneRow>, todo: List<&2, List<&2, Rat>>}

def Rref.step_on_pick(pick: Maybe<&2, Pair2<List<&2, Rat>, List<&2, List<&2, Rat>>>>, +col: Nat, done: List<&2, RrefDoneRow>, todo: List<&2, List<&2, Rat>>) -> RrefStep:
  match pick:
    case None{}:
      RrefNext{done, todo}
    case Some{Pair2{+piv, rest}}:
      +norm_piv = Row.scale(Rat.inv(Row.get(piv, col)), piv)
      +done2 = Rref.elim_done(done, norm_piv, col)
      +todo2 = Rref.elim_rows(rest, norm_piv, col)
      RrefNext{RrefDoneRow{col, norm_piv} <> done2, todo2}

def Rref.loop(rem: Nat, +col: Nat, +n: Nat, st: RrefStep) -> Maybe<&2, List<&2, Rat>>:
  match rem st:
    case 0n RrefNext{done, todo}:
      Rref.finish(done, todo, n)
    case 1n+g RrefNext{done, +todo}:
      Rref.loop(g, Nat.add(col, 1n), n, Rref.step_on_pick(Rref.pick_pivot(todo, col, Nil{}), col, done, todo))

def Rref.verify(res: Maybe<&2, List<&2, Rat>>, +ps: List<&2, List<&2, STerm>>, +target: List<&2, STerm>) -> Maybe<&2, List<&2, Rat>>:
  match res:
    case None{}:
      None{}
    case Some{+xs}:
      Bool.pick2(Maybe<&2, List<&2, Rat>>,
        SPoly.is_eq(SPoly.lincomb(ps, xs), target),
        Some{xs},
        None{})

def rref_solve(+ps: List<&2, List<&2, STerm>>, +target: List<&2, STerm>) -> Maybe<&2, List<&2, Rat>>:
  +n = List.length(&2, List<&2, STerm>, ps)
  +monos = MonoSet.add_polys(ps, MonoSet.add_poly(target, Nil{}))
  +mat = Rref.build_mat(monos, ps, target)
  Rref.verify(Rref.loop(n, 0n, n, RrefNext{Nil{}, mat}), ps, target)

# --- 3b. Exact Rational Phase-I + Phase-II Simplex (`simplex_solve`) ---

type SimplexRow is Data:
  SimplexRow{basis: Nat, active: Bool, vals: List<&2, Rat>}

type SimplexState is Data:
  SimplexState{rows: List<&2, SimplexRow>, obj: List<&2, Rat>, n: Nat, cols: Nat}

def SimplexState.rows(st: SimplexState) -> List<&2, SimplexRow>:
  match st:
    case SimplexState{rows, _, _, _}:
      rows

def SimplexState.obj(st: SimplexState) -> List<&2, Rat>:
  match st:
    case SimplexState{_, obj, _, _}:
      obj

def SimplexState.n(st: SimplexState) -> Nat:
  match st:
    case SimplexState{_, _, n, _}:
      n

def SimplexState.cols(st: SimplexState) -> Nat:
  match st:
    case SimplexState{_, _, _, cols}:
      cols

type LeavePick is Data:
  LeavePick{row_idx: Nat, ratio: Rat, bvar: Nat}

def Simplex.build_art_cols(m: Nat, +k: Nat, +r: Nat, rhs: Rat) -> List<&2, Rat>:
  match m:
    case 0n:
      rhs <> Nil{}
    case 1n+mp:
      Bool.pick2(Rat, Nat.is_eq(k, r), Rat.one(), Rat.zero()) <> Simplex.build_art_cols(mp, Nat.add(k, 1n), r, rhs)

def Simplex.build_real_cols(+mono: List<&2, U32>, ps: List<&2, List<&2, STerm>>, +flip: Bool, tail: List<&2, Rat>) -> List<&2, Rat>:
  match ps:
    case Nil{}:
      tail
    case p <> pt:
      +c = SPoly.coeff(p, mono)
      Bool.pick2(Rat, flip, Rat.neg(c), c) <> Simplex.build_real_cols(mono, pt, flip, tail)

def Simplex.build_rows(monos: List<&2, List<&2, U32>>, +r: Nat, +n: Nat, +m: Nat, +ps: List<&2, List<&2, STerm>>, +target: List<&2, STerm>) -> List<&2, SimplexRow>:
  match monos:
    case Nil{}:
      Nil{}
    case +mono <> mt:
      +br = SPoly.coeff(target, mono)
      +flip = Rat.is_neg(br)
      +rhs = Bool.pick2(Rat, flip, Rat.neg(br), br)
      +art = Simplex.build_art_cols(m, 0n, r, rhs)
      +vals = Simplex.build_real_cols(mono, ps, flip, art)
      SimplexRow{Nat.add(n, r), True{}, vals} <> Simplex.build_rows(mt, Nat.add(r, 1n), n, m, ps, target)

def Simplex.sum_rows(rows: List<&2, SimplexRow>, acc: List<&2, Rat>) -> List<&2, Rat>:
  match rows:
    case Nil{}:
      acc
    case SimplexRow{_, _, vals} <> rt:
      Simplex.sum_rows(rt, Row.add(acc, vals))

def Simplex.zero_art_in_obj(obj: List<&2, Rat>, +j: Nat, +n: Nat, +cols: Nat) -> List<&2, Rat>:
  match obj:
    case Nil{}:
      Nil{}
    case h <> t:
      +keep = Bool.or(Nat.is_lt(j, n), Nat.is_eq(j, cols))
      Bool.pick2(Rat, keep, h, Rat.zero()) <> Simplex.zero_art_in_obj(t, Nat.add(j, 1n), n, cols)

def Simplex.find_enter.if(+j: Nat, ok: Bool, rec: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match ok:
    case True{}:
      Some{j}
    case False{}:
      rec

def Simplex.find_enter(obj: List<&2, Rat>, +j: Nat, +n: Nat) -> Maybe<&2, Nat>:
  match obj:
    case Nil{}:
      None{}
    case h <> t:
      Simplex.find_enter.if(j, Bool.and(Nat.is_lt(j, n), Rat.is_neg(h)), Simplex.find_enter(t, Nat.add(j, 1n), n))

def Simplex.better_leave(+ratio: Rat, +bvar: Nat, best: Maybe<&2, LeavePick>) -> Bool:
  match best:
    case None{}:
      True{}
    case Some{LeavePick{_, +br, +bb}}:
      Bool.or(Rat.is_lt(ratio, br), Bool.and(Rat.is_eq(ratio, br), Nat.is_lt(bvar, bb)))

def Simplex.update_leave(+r: Nat, +bvar: Nat, +a_rq: Rat, +rhs: Rat, +best: Maybe<&2, LeavePick>) -> Maybe<&2, LeavePick>:
  match a_rq:
    case Rat{0n, _, _}:
      best
    case Rat{1n+_, True{}, _}:
      best
    case Rat{1n+_, False{}, _}:
      +ratio = Rat.div(rhs, a_rq)
      Bool.pick2(Maybe<&2, LeavePick>,
        Simplex.better_leave(ratio, bvar, best),
        Some{LeavePick{r, ratio, bvar}},
        best)

def Simplex.find_leave(rows: List<&2, SimplexRow>, +r: Nat, +q: Nat, +cols: Nat, +best: Maybe<&2, LeavePick>) -> Maybe<&2, LeavePick>:
  match rows:
    case Nil{}:
      best
    case SimplexRow{+bvar, False{}, _} <> rt:
      Simplex.find_leave(rt, Nat.add(r, 1n), q, cols, best)
    case SimplexRow{+bvar, True{}, +vals} <> rt:
      +nbest = Simplex.update_leave(r, bvar, Row.get(vals, q), Row.get(vals, cols), best)
      Simplex.find_leave(rt, Nat.add(r, 1n), q, cols, nbest)

def Simplex.get_row_vals(rows: List<&2, SimplexRow>, p: Nat) -> List<&2, Rat>:
  match rows p:
    case Nil{} _:
      Nil{}
    case SimplexRow{_, _, vals} <> _ 0n:
      vals
    case _ <> rt 1n+pp:
      Simplex.get_row_vals(rt, pp)

def Simplex.pivot_rows(rows: List<&2, SimplexRow>, +r: Nat, +p: Nat, +q: Nat, +piv_vals: List<&2, Rat>) -> List<&2, SimplexRow>:
  match rows:
    case Nil{}:
      Nil{}
    case SimplexRow{+bv, act, +vals} <> rt:
      +row_new = Bool.pick2(SimplexRow, Nat.is_eq(r, p),
        SimplexRow{q, True{}, piv_vals},
        Bool.pick2(SimplexRow, act,
          SimplexRow{bv, True{}, Row.elim(Row.get(vals, q), vals, piv_vals)},
          SimplexRow{bv, False{}, vals}))
      row_new <> Simplex.pivot_rows(rt, Nat.add(r, 1n), p, q, piv_vals)

def Simplex.pivot(+st: SimplexState, +p: Nat, +q: Nat) -> SimplexState:
  SimplexState{+rows, +obj, n, cols} = st
  +raw_piv = Simplex.get_row_vals(rows, p)
  +piv_val = Row.get(raw_piv, q)
  +piv_vals = Row.scale(Rat.inv(piv_val), raw_piv)
  +rows2 = Simplex.pivot_rows(rows, 0n, p, q, piv_vals)
  +obj2 = Row.elim(Row.get(obj, q), obj, piv_vals)
  SimplexState{rows2, obj2, n, cols}

type Phase1Step is Data:
  P1Done{st: SimplexState}
  P1Fail{}
  P1Cont{st: SimplexState}

def Simplex.p1_on_leave(+st: SimplexState, +q: Nat, leave: Maybe<&2, LeavePick>) -> Phase1Step:
  match leave:
    case None{}:
      P1Fail{}
    case Some{LeavePick{p, _, _}}:
      P1Cont{Simplex.pivot(st, p, q)}

def Simplex.p1_on_enter(+st: SimplexState, enter: Maybe<&2, Nat>) -> Phase1Step:
  match enter:
    case None{}:
      P1Done{st}
    case Some{+q}:
      Simplex.p1_on_leave(st, q, Simplex.find_leave(SimplexState.rows(st), 0n, q, SimplexState.cols(st), None{}))

def Simplex.p1_step(+st: SimplexState) -> Phase1Step:
  Simplex.p1_on_enter(st, Simplex.find_enter(SimplexState.obj(st), 0n, SimplexState.n(st)))

def Simplex.p1_loop(fuel: Nat, st: Phase1Step) -> Maybe<&2, SimplexState>:
  match fuel st:
    case 0n P1Done{s}:
      Some{s}
    case 0n _:
      None{}
    case 1n+_ P1Done{s}:
      Some{s}
    case 1n+_ P1Fail{}:
      None{}
    case 1n+g P1Cont{s}:
      Simplex.p1_loop(g, Simplex.p1_step(s))

def Simplex.extract_xs(rows: List<&2, SimplexRow>, +n: Nat, +cols: Nat, +xs: List<&2, Rat>) -> List<&2, Rat>:
  match rows:
    case Nil{}:
      xs
    case SimplexRow{_, False{}, _} <> rt:
      Simplex.extract_xs(rt, n, cols, xs)
    case SimplexRow{+bv, True{}, vals} <> rt:
      +xs2 = Bool.pick2(List<&2, Rat>, Nat.is_lt(bv, n),
        List2.set(Rat, xs, bv, Rat.add(Row.get(xs, bv), Row.get(vals, cols))),
        xs)
      Simplex.extract_xs(rt, n, cols, xs2)

def Simplex.check_xs(+xs: List<&2, Rat>, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>, +req_strict: Bool) -> Maybe<&2, List<&2, Rat>>:
  +ok_nn = Row.all_nonneg(xs)
  +ok_st = Bool.or(Bool.not(req_strict), Row.has_strict_pos(xs, strict))
  +ok_eq = SPoly.is_eq(SPoly.lincomb(polys, xs), target)
  Bool.pick2(Maybe<&2, List<&2, Rat>>,
    Bool.and(ok_nn, Bool.and(ok_st, ok_eq)),
    Some{xs},
    None{})

def Simplex.extract_valid(+st: SimplexState, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>, +req_strict: Bool) -> Maybe<&2, List<&2, Rat>>:
  SimplexState{rows, _, +n, cols} = st
  +xs = Simplex.extract_xs(rows, n, cols, Row.zeros(n))
  Simplex.check_xs(xs, polys, strict, target, req_strict)

# --- Phase II: drive out zero artificials & maximize sum of strict weights ---

def Simplex.find_nonzero_col.if(+j: Nat, ok: Bool, rec: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match ok:
    case True{}:
      Some{j}
    case False{}:
      rec

def Simplex.find_nonzero_col(vals: List<&2, Rat>, +j: Nat, +n: Nat) -> Maybe<&2, Nat>:
  match vals:
    case Nil{}:
      None{}
    case h <> t:
      Simplex.find_nonzero_col.if(j, Bool.and(Nat.is_lt(j, n), Bool.not(Rat.is_zero(h))), Simplex.find_nonzero_col(t, Nat.add(j, 1n), n))

def Simplex.deactivate_row(rows: List<&2, SimplexRow>, r: Nat) -> List<&2, SimplexRow>:
  match rows r:
    case Nil{} _:
      Nil{}
    case SimplexRow{bv, _, vals} <> rt 0n:
      SimplexRow{bv, False{}, vals} <> rt
    case h <> rt 1n+rp:
      h <> Simplex.deactivate_row(rt, rp)

def Simplex.get_row(rows: List<&2, SimplexRow>, r: Nat) -> Maybe<&2, SimplexRow>:
  match rows r:
    case Nil{} _:
      None{}
    case h <> _ 0n:
      Some{h}
    case _ <> rt 1n+rp:
      Simplex.get_row(rt, rp)

def Simplex.drive_on_col(+st: SimplexState, +r: Nat, col: Maybe<&2, Nat>) -> SimplexState:
  match col:
    case Some{j}:
      Simplex.pivot(st, r, j)
    case None{}:
      SimplexState{Simplex.deactivate_row(SimplexState.rows(st), r), SimplexState.obj(st), SimplexState.n(st), SimplexState.cols(st)}

def Simplex.drive_on_row.if(do_drive: Bool, +st: SimplexState, +r: Nat, +n: Nat, vals: List<&2, Rat>) -> SimplexState:
  match do_drive:
    case True{}:
      Simplex.drive_on_col(st, r, Simplex.find_nonzero_col(vals, 0n, n))
    case False{}:
      st

def Simplex.drive_on_row(+st: SimplexState, +r: Nat, mr: Maybe<&2, SimplexRow>) -> SimplexState:
  match mr:
    case None{}:
      st
    case Some{SimplexRow{+bv, act, vals}}:
      +n = SimplexState.n(st)
      Simplex.drive_on_row.if(Bool.and(act, Nat.is_ge(bv, n)), st, r, n, vals)

def Simplex.drive_out(rem: Nat, +r: Nat, +st: SimplexState) -> SimplexState:
  match rem:
    case 0n:
      st
    case 1n+g:
      Simplex.drive_out(g, Nat.add(r, 1n), Simplex.drive_on_row(st, r, Simplex.get_row(SimplexState.rows(st), r)))

def Simplex.p2_init_obj_real(strict: List<&2, Bool>, tail: List<&2, Rat>) -> List<&2, Rat>:
  match strict:
    case Nil{}:
      tail
    case s <> st:
      Bool.pick2(Rat, s, Rat.neg(Rat.one()), Rat.zero()) <> Simplex.p2_init_obj_real(st, tail)

def Simplex.p2_elim_obj(rows: List<&2, SimplexRow>, +n: Nat, +obj: List<&2, Rat>) -> List<&2, Rat>:
  match rows:
    case Nil{}:
      obj
    case SimplexRow{_, False{}, _} <> rt:
      Simplex.p2_elim_obj(rt, n, obj)
    case SimplexRow{+bv, True{}, vals} <> rt:
      +obj2 = Bool.pick2(List<&2, Rat>, Nat.is_lt(bv, n),
        Row.elim(Row.get(obj, bv), obj, vals),
        obj)
      Simplex.p2_elim_obj(rt, n, obj2)

def Simplex.setup_p2(+st: SimplexState, strict: List<&2, Bool>) -> SimplexState:
  +m = List.length(&2, SimplexRow, SimplexState.rows(st))
  +st1 = Simplex.drive_out(m, 0n, st)
  +rows1 = SimplexState.rows(st1)
  +n1 = SimplexState.n(st1)
  +cols1 = SimplexState.cols(st1)
  +tail_zeros = Row.zeros(Nat.add(Nat.sub(cols1, n1), 1n))
  +raw_obj = Simplex.p2_init_obj_real(strict, tail_zeros)
  +obj2 = Simplex.p2_elim_obj(rows1, n1, raw_obj)
  SimplexState{rows1, obj2, n1, cols1}

def Simplex.ray_xs(rows: List<&2, SimplexRow>, +n: Nat, +q: Nat, +cols: Nat, +xs: List<&2, Rat>) -> List<&2, Rat>:
  match rows:
    case Nil{}:
      xs
    case SimplexRow{_, False{}, _} <> rt:
      Simplex.ray_xs(rt, n, q, cols, xs)
    case SimplexRow{+bv, True{}, +vals} <> rt:
      +val = Rat.sub(Row.get(vals, cols), Row.get(vals, q))
      +xs2 = Bool.pick2(List<&2, Rat>, Nat.is_lt(bv, n),
        List2.set(Rat, xs, bv, val),
        xs)
      Simplex.ray_xs(rt, n, q, cols, xs2)

type Phase2Step is Data:
  P2Win{xs: List<&2, Rat>}
  P2Fail{}
  P2Cont{st: SimplexState}

def Simplex.p2_on_ray(res: Maybe<&2, List<&2, Rat>>) -> Phase2Step:
  match res:
    case Some{xs}:
      P2Win{xs}
    case None{}:
      P2Fail{}

def Simplex.p2_on_leave(+st: SimplexState, +q: Nat, leave: Maybe<&2, LeavePick>, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>) -> Phase2Step:
  match leave:
    case Some{LeavePick{p, _, _}}:
      P2Cont{Simplex.pivot(st, p, q)}
    case None{}:
      +n = SimplexState.n(st)
      +xs0 = List2.set(Rat, Row.zeros(n), q, Rat.one())
      +xs = Simplex.ray_xs(SimplexState.rows(st), n, q, SimplexState.cols(st), xs0)
      Simplex.p2_on_ray(Simplex.check_xs(xs, polys, strict, target, True{}))

def Simplex.p2_on_enter(+st: SimplexState, enter: Maybe<&2, Nat>, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>) -> Phase2Step:
  match enter:
    case None{}:
      P2Fail{}
    case Some{+q}:
      Simplex.p2_on_leave(st, q, Simplex.find_leave(SimplexState.rows(st), 0n, q, SimplexState.cols(st), None{}), polys, strict, target)

def Simplex.p2_check_cur(+st: SimplexState, cur: Maybe<&2, List<&2, Rat>>, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>) -> Phase2Step:
  match cur:
    case Some{xs}:
      P2Win{xs}
    case None{}:
      Simplex.p2_on_enter(st, Simplex.find_enter(SimplexState.obj(st), 0n, SimplexState.n(st)), polys, strict, target)

def Simplex.p2_step(+st: SimplexState, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>) -> Phase2Step:
  Simplex.p2_check_cur(st, Simplex.extract_valid(st, polys, strict, target, True{}), polys, strict, target)

def Simplex.p2_loop(fuel: Nat, st: Phase2Step, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>) -> Maybe<&2, List<&2, Rat>>:
  match fuel st:
    case 0n P2Win{xs}:
      Some{xs}
    case 0n P2Cont{s}:
      Simplex.extract_valid(s, polys, strict, target, True{})
    case 0n P2Fail{}:
      None{}
    case 1n+_ P2Win{xs}:
      Some{xs}
    case 1n+_ P2Fail{}:
      None{}
    case 1n+g P2Cont{s}:
      Simplex.p2_loop(g, Simplex.p2_step(s, polys, strict, target), polys, strict, target)

def Simplex.after_p1_val(+st: SimplexState, cur: Maybe<&2, List<&2, Rat>>, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>, +req_strict: Bool) -> Maybe<&2, List<&2, Rat>>:
  match cur:
    case Some{xs}:
      Some{xs}
    case None{}:
      match req_strict:
        case False{}:
          None{}
        case True{}:
          +st2 = Simplex.setup_p2(st, strict)
          Simplex.p2_loop(128n, P2Cont{st2}, polys, strict, target)

def Simplex.after_p1.if(ok: Bool, +st: SimplexState, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>, +req_strict: Bool) -> Maybe<&2, List<&2, Rat>>:
  match ok:
    case True{}:
      Simplex.after_p1_val(st, Simplex.extract_valid(st, polys, strict, target, req_strict), polys, strict, target, req_strict)
    case False{}:
      None{}

def Simplex.after_p1(res: Maybe<&2, SimplexState>, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>, +req_strict: Bool) -> Maybe<&2, List<&2, Rat>>:
  match res:
    case None{}:
      None{}
    case Some{+st}:
      Simplex.after_p1.if(Rat.is_zero(Row.get(SimplexState.obj(st), SimplexState.cols(st))), st, polys, strict, target, req_strict)

def Simplex.find_zero_strict(polys: List<&2, List<&2, STerm>>, strict: List<&2, Bool>, +j: Nat) -> Maybe<&2, Nat>:
  match polys strict:
    case Nil{} _:
      None{}
    case _ Nil{}:
      None{}
    case p <> pt s <> st:
      Bool.pick2(Maybe<&2, Nat>,
        Bool.and(s, SPoly.is_zero(p)),
        Some{j},
        Simplex.find_zero_strict(pt, st, Nat.add(j, 1n)))

def Simplex.zero_case_strict(mj: Maybe<&2, Nat>, +n: Nat) -> Maybe<&2, List<&2, Rat>>:
  match mj:
    case None{}:
      None{}
    case Some{j}:
      Some{List2.set(Rat, Row.zeros(n), j, Rat.one())}

def Simplex.run_nonempty(+polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>, +req_strict: Bool, +monos: List<&2, List<&2, U32>>, +n: Nat, +m: Nat) -> Maybe<&2, List<&2, Rat>>:
  +cols = Nat.add(n, m)
  +rows = Simplex.build_rows(monos, 0n, n, m, polys, target)
  +sum0 = Simplex.sum_rows(rows, Row.zeros(Nat.add(cols, 1n)))
  +obj0 = Simplex.zero_art_in_obj(Row.neg(sum0), 0n, n, cols)
  Simplex.after_p1(Simplex.p1_loop(256n, P1Cont{SimplexState{rows, obj0, n, cols}}), polys, strict, target, req_strict)

def Simplex.dispatch.if(ok: Bool, +polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>, +req_strict: Bool, +monos: List<&2, List<&2, U32>>, +n: Nat, +m: Nat) -> Maybe<&2, List<&2, Rat>>:
  match ok:
    case True{}:
      Simplex.run_nonempty(polys, strict, target, req_strict, monos, n, m)
    case False{}:
      None{}

def Simplex.dispatch(+polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>, +req_strict: Bool, +monos: List<&2, List<&2, U32>>, +n: Nat, +m: Nat) -> Maybe<&2, List<&2, Rat>>:
  match n m:
    case _ 0n:
      Bool.pick2(Maybe<&2, List<&2, Rat>>, req_strict,
        Simplex.zero_case_strict(Simplex.find_zero_strict(polys, strict, 0n), n),
        Some{Row.zeros(n)})
    case 0n 1n+_:
      None{}
    case 1n+_ 1n+_:
      Simplex.dispatch.if(Bool.and(Nat.is_le(m, 96n), Nat.is_le(n, 160n)), polys, strict, target, req_strict, monos, n, m)

def simplex_solve(+polys: List<&2, List<&2, STerm>>, +strict: List<&2, Bool>, +target: List<&2, STerm>, +req_strict: Bool) -> Maybe<&2, List<&2, Rat>>:
  +n = List.length(&2, List<&2, STerm>, polys)
  +monos = MonoSet.add_polys(polys, MonoSet.add_poly(target, Nil{}))
  +m = List.length(&2, List<&2, U32>, monos)
  Simplex.dispatch(polys, strict, target, req_strict, monos, n, m)

# ----------------------------------------------------------------------------
# 4. Ideal Membership / Cofactor Solver (`solve_eq_cofactors`)
# ----------------------------------------------------------------------------

def PolyVec.zeros(m: Nat) -> List<&2, List<&2, STerm>>:
  List.replicate(List<&2, STerm>, m, Nil{})

def PolyVec.unit(m: Nat, idx: Nat) -> List<&2, List<&2, STerm>>:
  List2.set(List<&2, STerm>, PolyVec.zeros(m), idx, SPoly.const(Rat.one()))

def PolyVec.add(v1: List<&2, List<&2, STerm>>, v2: List<&2, List<&2, STerm>>) -> List<&2, List<&2, STerm>>:
  match v1 v2:
    case Nil{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case a <> at b <> bt:
      SPoly.add(a, b) <> PolyVec.add(at, bt)

def PolyVec.sub(v1: List<&2, List<&2, STerm>>, v2: List<&2, List<&2, STerm>>) -> List<&2, List<&2, STerm>>:
  match v1 v2:
    case Nil{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case a <> at b <> bt:
      SPoly.sub(a, b) <> PolyVec.sub(at, bt)

def PolyVec.mul_term(+c: Rat, +m: List<&2, U32>, v: List<&2, List<&2, STerm>>) -> List<&2, List<&2, STerm>>:
  match v:
    case Nil{}:
      Nil{}
    case p <> pt:
      SPoly.mul_term(c, m, p) <> PolyVec.mul_term(c, m, pt)

def PolyVec.to_sexprs(v: List<&2, List<&2, STerm>>) -> List<&2, SExpr>:
  match v:
    case Nil{}:
      Nil{}
    case p <> pt:
      SPoly.to_sexpr(p) <> PolyVec.to_sexprs(pt)

def RatVec.to_sexprs(ws: List<&2, Rat>) -> List<&2, SExpr>:
  match ws:
    case Nil{}:
      Nil{}
    case w <> wt:
      SC{w} <> RatVec.to_sexprs(wt)

def Eq.verify(cofs: Maybe<&2, List<&2, SExpr>>, +target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  match cofs:
    case None{}:
      None{}
    case Some{+cs}:
      Bool.pick2(Maybe<&2, List<&2, SExpr>>,
        SPoly.is_eq(SPoly.sexpr_lincomb(hyps, cs), target),
        Some{cs},
        None{})

def Maybe2.or_else(-A: Data, a: Maybe<&2, A>, b: Maybe<&2, A>) -> Maybe<&2, A>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b

# --- 4a. Cofactor-Tracked Multivariate Division & Bounded Groebner Basis ---

type GBElem is Data:
  GBElem{poly: List<&2, STerm>, repr: List<&2, List<&2, STerm>>}

def GB.init_basis(hyps: List<&2, List<&2, STerm>>, +idx: Nat, +m: Nat) -> List<&2, GBElem>:
  match hyps:
    case Nil{}:
      Nil{}
    case Nil{} <> ht:
      GB.init_basis(ht, Nat.add(idx, 1n), m)
    case (t <> ts) <> ht:
      GBElem{t <> ts, PolyVec.unit(m, idx)} <> GB.init_basis(ht, Nat.add(idx, 1n), m)

type GBDivHit is Data:
  GBDivHit{q_coeff: Rat, q_mono: List<&2, U32>, bpoly: List<&2, STerm>, brepr: List<&2, List<&2, STerm>>}

def GB.find_div.on_div(md: Maybe<&2, List<&2, U32>>, +lc: Rat, +bc: Rat, bp: List<&2, STerm>, brepr: List<&2, List<&2, STerm>>, rec: Maybe<&2, GBDivHit>) -> Maybe<&2, GBDivHit>:
  match md:
    case Some{qm}:
      Some{GBDivHit{Rat.div(lc, bc), qm, bp, brepr}}
    case None{}:
      rec

def GB.find_div(basis: List<&2, GBElem>, +lc: Rat, +lm: List<&2, U32>) -> Maybe<&2, GBDivHit>:
  match basis:
    case Nil{}:
      None{}
    case GBElem{Nil{}, _} <> bt:
      GB.find_div(bt, lc, lm)
    case GBElem{STerm{+bc, +bm} <> btail, brepr} <> bt:
      GB.find_div.on_div(SMono.div(lm, bm), lc, bc, STerm{bc, bm} <> btail, brepr, GB.find_div(bt, lc, lm))

type GBRedStep is Data:
  GBRedDone{rem: List<&2, STerm>, cof: List<&2, List<&2, STerm>>}
  GBRedCont{cur: List<&2, STerm>, rem: List<&2, STerm>, cof: List<&2, List<&2, STerm>>}

def GB.red_on_hit(hit: Maybe<&2, GBDivHit>, +cur: List<&2, STerm>, +head: STerm, tail: List<&2, STerm>, +rem: List<&2, STerm>, +cof: List<&2, List<&2, STerm>>) -> GBRedStep:
  match hit:
    case Some{GBDivHit{+qc, +qm, bp, brepr}}:
      +cur2 = SPoly.sub(cur, SPoly.mul_term(qc, qm, bp))
      +cof2 = PolyVec.add(cof, PolyVec.mul_term(qc, qm, brepr))
      GBRedCont{cur2, rem, cof2}
    case None{}:
      +rem2 = SPoly.add(rem, head <> Nil{})
      GBRedCont{tail, rem2, cof}

def GB.red_step(cur: List<&2, STerm>, rem: List<&2, STerm>, cof: List<&2, List<&2, STerm>>, +basis: List<&2, GBElem>) -> GBRedStep:
  match cur:
    case Nil{}:
      GBRedDone{rem, cof}
    case STerm{+lc, +lm} <> +tail:
      +hd = {STerm{lc, lm} : STerm}
      +full = {hd <> tail : List<&2, STerm>}
      GB.red_on_hit(GB.find_div(basis, lc, lm), full, hd, tail, rem, cof)

def GB.red_loop(fuel: Nat, st: GBRedStep, +basis: List<&2, GBElem>) -> Pair2<List<&2, STerm>, List<&2, List<&2, STerm>>>:
  match fuel st:
    case 0n GBRedDone{rem, cof}:
      Pair2{rem, cof}
    case 0n GBRedCont{cur, rem, cof}:
      Pair2{SPoly.add(cur, rem), cof}
    case 1n+_ GBRedDone{rem, cof}:
      Pair2{rem, cof}
    case 1n+g GBRedCont{cur, rem, cof}:
      GB.red_loop(g, GB.red_step(cur, rem, cof, basis), basis)

def GB.reduce(fuel: Nat, p: List<&2, STerm>, +basis: List<&2, GBElem>, m: Nat) -> Pair2<List<&2, STerm>, List<&2, List<&2, STerm>>>:
  GB.red_loop(fuel, GBRedCont{p, Nil{}, PolyVec.zeros(m)}, basis)

def SMono.shares_var(m1: List<&2, U32>, +m2: List<&2, U32>) -> Bool:
  match m1:
    case Nil{}:
      False{}
    case h <> t:
      Bool.or(List2.contains_u32(h, m2), SMono.shares_var(t, m2))

def GB.spoly_from_divs(dq1: Maybe<&2, List<&2, U32>>, dq2: Maybe<&2, List<&2, U32>>, +c1: Rat, +p1: List<&2, STerm>, +r1: List<&2, List<&2, STerm>>, +c2: Rat, +p2: List<&2, STerm>, +r2: List<&2, List<&2, STerm>>) -> Maybe<&2, GBElem>:
  match dq1 dq2:
    case Some{+q1} Some{+q2}:
      +inv1 = Rat.inv(c1)
      +inv2 = Rat.inv(c2)
      +sp = SPoly.sub(SPoly.mul_term(inv1, q1, p1), SPoly.mul_term(inv2, q2, p2))
      +sr = PolyVec.sub(PolyVec.mul_term(inv1, q1, r1), PolyVec.mul_term(inv2, q2, r2))
      Some{GBElem{sp, sr}}
    case _ _:
      None{}

def GB.mk_spoly(b1: GBElem, b2: GBElem) -> Maybe<&2, GBElem>:
  match b1 b2:
    case GBElem{STerm{+c1, +m1} <> t1, r1} GBElem{STerm{+c2, +m2} <> t2, r2}:
      +p1 = {STerm{c1, m1} <> t1 : List<&2, STerm>}
      +p2 = {STerm{c2, m2} <> t2 : List<&2, STerm>}
      +lcm = SMono.lcm(m1, m2)
      Bool.pick2(Maybe<&2, GBElem>,
        SMono.shares_var(m1, m2),
        GB.spoly_from_divs(SMono.div(lcm, m1), SMono.div(lcm, m2), c1, p1, r1, c2, p2, r2),
        None{})
    case _ _:
      None{}

def GB.try_add_spoly(msp: Maybe<&2, GBElem>, +basis: List<&2, GBElem>, +m: Nat) -> List<&2, GBElem>:
  match msp:
    case None{}:
      basis
    case Some{GBElem{sp, sr}}:
      +res = GB.reduce(48n, sp, basis, m)
      +rem = Pair2.fst(List<&2, STerm>, List<&2, List<&2, STerm>>, res)
      +red_cof = Pair2.snd(List<&2, STerm>, List<&2, List<&2, STerm>>, res)
      Bool.pick2(List<&2, GBElem>,
        Bool.or(SPoly.is_zero(rem), Nat.is_ge(SPoly.deg(rem), 7n)),
        basis,
        List.append(&2, GBElem, basis, GBElem{rem, PolyVec.sub(sr, red_cof)} <> Nil{}))

def GB.complete_with(others: List<&2, GBElem>, +b1: GBElem, +basis: List<&2, GBElem>, +m: Nat) -> List<&2, GBElem>:
  match others:
    case Nil{}:
      basis
    case +b2 <> bt:
      +cap_ok = Nat.is_lt(List.length(&2, GBElem, basis), 14n)
      +basis2 = Bool.pick2(List<&2, GBElem>, cap_ok, GB.try_add_spoly(GB.mk_spoly(b1, b2), basis, m), basis)
      GB.complete_with(bt, b1, basis2, m)

def GB.complete_pairs(rem: List<&2, GBElem>, +basis: List<&2, GBElem>, +m: Nat) -> List<&2, GBElem>:
  match rem:
    case Nil{}:
      basis
    case +b1 <> +bt:
      +basis2 = GB.complete_with(bt, b1, basis, m)
      GB.complete_pairs(bt, basis2, m)

def GB.solve_with_basis(+target: List<&2, STerm>, +basis: List<&2, GBElem>, +m: Nat) -> Maybe<&2, List<&2, SExpr>>:
  +res = GB.reduce(96n, target, basis, m)
  +rem = Pair2.fst(List<&2, STerm>, List<&2, List<&2, STerm>>, res)
  +cof = Pair2.snd(List<&2, STerm>, List<&2, List<&2, STerm>>, res)
  Bool.pick2(Maybe<&2, List<&2, SExpr>>,
    SPoly.is_zero(rem),
    Some{PolyVec.to_sexprs(cof)},
    None{})

def GB.solve.on_r0(r0: Maybe<&2, List<&2, SExpr>>, +target: List<&2, STerm>, +b0: List<&2, GBElem>, +m: Nat) -> Maybe<&2, List<&2, SExpr>>:
  match r0:
    case Some{cs}:
      Some{cs}
    case None{}:
      +b1 = Bool.pick2(List<&2, GBElem>, Nat.is_le(List.length(&2, GBElem, b0), 8n), GB.complete_pairs(b0, b0, m), b0)
      GB.solve_with_basis(target, b1, m)

def GB.solve(+target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  +m = List.length(&2, List<&2, STerm>, hyps)
  +b0 = GB.init_basis(hyps, 0n, m)
  GB.solve.on_r0(GB.solve_with_basis(target, b0, m), target, b0, m)

# --- 4b. Single-Variable Substitution Elimination with Exact Cofactor Tracking ---

type SubstRule is Data:
  SubstRule{hyp_idx: Nat, var: U32, c_inv: Rat, rhs: List<&2, STerm>}

def Subst.poly_has_var(p: List<&2, STerm>, +v: U32) -> Bool:
  match p:
    case Nil{}:
      False{}
    case STerm{_, m} <> t:
      Bool.or(List2.contains_u32(v, m), Subst.poly_has_var(t, v))

def Subst.remove_var_term(p: List<&2, STerm>, +v: U32) -> List<&2, STerm>:
  match p:
    case Nil{}:
      Nil{}
    case STerm{c, +m} <> t:
      +rest = Subst.remove_var_term(t, v)
      Bool.pick2(List<&2, STerm>,
        SMono.is_eq(m, v <> Nil{}),
        rest,
        STerm{c, m} <> rest)

def Subst.find_linear_var(terms: List<&2, STerm>, +full_p: List<&2, STerm>, +idx: Nat) -> Maybe<&2, SubstRule>:
  match terms:
    case Nil{}:
      None{}
    case STerm{+c, +v <> Nil{}} <> t:
      +rest_p = Subst.remove_var_term(full_p, v)
      +clean = Bool.and(Bool.not(Rat.is_zero(c)), Bool.not(Subst.poly_has_var(rest_p, v)))
      +c_inv = Rat.inv(c)
      +rhs = SPoly.scale(Rat.neg(c_inv), rest_p)
      Bool.pick2(Maybe<&2, SubstRule>,
        clean,
        Some{SubstRule{idx, v, c_inv, rhs}},
        Subst.find_linear_var(t, full_p, idx))
    case _ <> t:
      Subst.find_linear_var(t, full_p, idx)

def Subst.cons_opt(mr: Maybe<&2, SubstRule>, tail: List<&2, SubstRule>) -> List<&2, SubstRule>:
  match mr:
    case None{}:
      tail
    case Some{r}:
      r <> tail

def Subst.extract_rules(hyps: List<&2, List<&2, STerm>>, +idx: Nat) -> List<&2, SubstRule>:
  match hyps:
    case Nil{}:
      Nil{}
    case +h <> ht:
      Subst.cons_opt(Subst.find_linear_var(h, h, idx), Subst.extract_rules(ht, Nat.add(idx, 1n)))

def Subst.pass_on_div(md: Maybe<&2, List<&2, U32>>, +tc: Rat, tm: List<&2, U32>, +c_inv: Rat, +rhs: List<&2, STerm>, next_p: List<&2, STerm>, q_acc: List<&2, STerm>) -> Pair2<List<&2, STerm>, List<&2, STerm>>:
  match md:
    case Some{+m1}:
      +p2 = SPoly.add(next_p, SPoly.mul_term(tc, m1, rhs))
      +q2 = SPoly.add(q_acc, SPoly.term(Rat.mul(tc, c_inv), m1))
      Pair2{p2, q2}
    case None{}:
      Pair2{SPoly.add(next_p, STerm{tc, tm} <> Nil{}), q_acc}

def Subst.pass(p: List<&2, STerm>, +v: U32, +c_inv: Rat, +rhs: List<&2, STerm>, next_p: List<&2, STerm>, q_acc: List<&2, STerm>) -> Pair2<List<&2, STerm>, List<&2, STerm>>:
  match p:
    case Nil{}:
      Pair2{next_p, q_acc}
    case STerm{+tc, +tm} <> t:
      +step = Subst.pass_on_div(SMono.div(tm, v <> Nil{}), tc, tm, c_inv, rhs, next_p, q_acc)
      Subst.pass(t, v, c_inv, rhs, Pair2.fst(List<&2, STerm>, List<&2, STerm>, step), Pair2.snd(List<&2, STerm>, List<&2, STerm>, step))

type SubstStep is Data:
  SubDone{p: List<&2, STerm>, q: List<&2, STerm>}
  SubCont{p: List<&2, STerm>, q: List<&2, STerm>}

def Subst.one_step.if(has_v: Bool, +p: List<&2, STerm>, +v: U32, +c_inv: Rat, +rhs: List<&2, STerm>, +q_acc: List<&2, STerm>) -> SubstStep:
  match has_v:
    case False{}:
      SubDone{p, q_acc}
    case True{}:
      +step = Subst.pass(p, v, c_inv, rhs, Nil{}, q_acc)
      SubCont{Pair2.fst(List<&2, STerm>, List<&2, STerm>, step), Pair2.snd(List<&2, STerm>, List<&2, STerm>, step)}

def Subst.apply_loop(fuel: Nat, st: SubstStep, +v: U32, +c_inv: Rat, +rhs: List<&2, STerm>) -> Pair2<List<&2, STerm>, List<&2, STerm>>:
  match fuel st:
    case 0n SubDone{p, q}:
      Pair2{p, q}
    case 0n SubCont{p, q}:
      Pair2{p, q}
    case 1n+_ SubDone{p, q}:
      Pair2{p, q}
    case 1n+g SubCont{+p, +q}:
      Subst.apply_loop(g, Subst.one_step.if(Subst.poly_has_var(p, v), p, v, c_inv, rhs, q), v, c_inv, rhs)

def Subst.apply_one(fuel: Nat, +p: List<&2, STerm>, +v: U32, +c_inv: Rat, +rhs: List<&2, STerm>, +q_acc: List<&2, STerm>) -> Pair2<List<&2, STerm>, List<&2, STerm>>:
  Subst.apply_loop(fuel, SubCont{p, q_acc}, v, c_inv, rhs)

def Subst.apply_all(rules: List<&2, SubstRule>, +p: List<&2, STerm>, +cofs: List<&2, List<&2, STerm>>) -> Pair2<List<&2, STerm>, List<&2, List<&2, STerm>>>:
  match rules:
    case Nil{}:
      Pair2{p, cofs}
    case SubstRule{+hidx, v, c_inv, rhs} <> rt:
      +res = Subst.apply_one(16n, p, v, c_inv, rhs, Nil{})
      +p2 = Pair2.fst(List<&2, STerm>, List<&2, STerm>, res)
      +q = Pair2.snd(List<&2, STerm>, List<&2, STerm>, res)
      +old_q = List2.get_default(List<&2, STerm>, cofs, hidx, Nil{})
      +cofs2 = List2.set(List<&2, STerm>, cofs, hidx, SPoly.add(old_q, q))
      Subst.apply_all(rt, p2, cofs2)

def Subst.add_rat_vec(cofs: List<&2, List<&2, STerm>>, ws: List<&2, Rat>) -> List<&2, List<&2, STerm>>:
  match cofs ws:
    case Nil{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case c <> ct w <> wt:
      SPoly.add(c, SPoly.const(w)) <> Subst.add_rat_vec(ct, wt)

def Subst.combine_rref(mr: Maybe<&2, List<&2, Rat>>, +cofs: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  match mr:
    case None{}:
      None{}
    case Some{ws}:
      Some{PolyVec.to_sexprs(Subst.add_rat_vec(cofs, ws))}

def Subst.add_sexpr_vec(cofs: List<&2, List<&2, STerm>>, cs: List<&2, SExpr>) -> List<&2, SExpr>:
  match cofs cs:
    case Nil{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case c <> ct s <> st:
      SPoly.to_sexpr(SPoly.add(c, SPoly.norm(s))) <> Subst.add_sexpr_vec(ct, st)

def Subst.combine_sexpr(ms: Maybe<&2, List<&2, SExpr>>, +cofs: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  match ms:
    case None{}:
      None{}
    case Some{cs}:
      Some{Subst.add_sexpr_vec(cofs, cs)}

def Subst.solve.after_rref(mr: Maybe<&2, List<&2, SExpr>>, +rem: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>, +cofs: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  match mr:
    case Some{cs}:
      Some{cs}
    case None{}:
      Subst.combine_sexpr(GB.solve(rem, hyps), cofs)

def Subst.solve.on_rem(is_z: Bool, +rem: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>, +cofs: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  match is_z:
    case True{}:
      Some{PolyVec.to_sexprs(cofs)}
    case False{}:
      Subst.solve.after_rref(Subst.combine_rref(rref_solve(hyps, rem), cofs), rem, hyps, cofs)

def Subst.solve.on_rules(rules: List<&2, SubstRule>, +target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>, +m: Nat) -> Maybe<&2, List<&2, SExpr>>:
  match rules:
    case Nil{}:
      None{}
    case r <> rt:
      +res = Subst.apply_all(r <> rt, target, PolyVec.zeros(m))
      +rem = Pair2.fst(List<&2, STerm>, List<&2, List<&2, STerm>>, res)
      +cofs = Pair2.snd(List<&2, STerm>, List<&2, List<&2, STerm>>, res)
      Subst.solve.on_rem(SPoly.is_zero(rem), rem, hyps, cofs)

def Subst.solve(+target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  +m = List.length(&2, List<&2, STerm>, hyps)
  Subst.solve.on_rules(Subst.extract_rules(hyps, 0n), target, hyps, m)

# --- 4c. Macaulay Shifted-Monomial Linear RREF ---

type ShiftedHyp is Data:
  ShiftedHyp{hyp_idx: Nat, shift_m: List<&2, U32>, poly: List<&2, STerm>}

def Mac.var_monos(vs: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match vs:
    case Nil{}:
      Nil{}
    case v <> vt:
      (v <> Nil{}) <> Mac.var_monos(vt)

def Mac.deg2_with(+v1: U32, vs: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match vs:
    case Nil{}:
      Nil{}
    case v2 <> vt:
      SMono.mul(v1 <> Nil{}, v2 <> Nil{}) <> Mac.deg2_with(v1, vt)

def Mac.deg2_monos(vs: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match vs:
    case Nil{}:
      Nil{}
    case +v1 <> +vt:
      List.append(&2, List<&2, U32>, Mac.deg2_with(v1, v1 <> vt), Mac.deg2_monos(vt))

def Mac.shift_one(+hidx: Nat, +h: List<&2, STerm>, shifts: List<&2, List<&2, U32>>, +max_deg: Nat) -> List<&2, ShiftedHyp>:
  match shifts:
    case Nil{}:
      Nil{}
    case +sm <> st:
      +sp = SPoly.mul_term(Rat.one(), sm, h)
      +rest = Mac.shift_one(hidx, h, st, max_deg)
      Bool.pick2(List<&2, ShiftedHyp>,
        Bool.and(Bool.not(SPoly.is_zero(sp)), Nat.is_le(SPoly.deg(sp), max_deg)),
        ShiftedHyp{hidx, sm, sp} <> rest,
        rest)

def Mac.build_shifted(hyps: List<&2, List<&2, STerm>>, +idx: Nat, +shifts: List<&2, List<&2, U32>>, +max_deg: Nat) -> List<&2, ShiftedHyp>:
  match hyps:
    case Nil{}:
      Nil{}
    case h <> ht:
      List.append(&2, ShiftedHyp, Mac.shift_one(idx, h, shifts, max_deg), Mac.build_shifted(ht, Nat.add(idx, 1n), shifts, max_deg))

def Mac.extract_polys(shs: List<&2, ShiftedHyp>) -> List<&2, List<&2, STerm>>:
  match shs:
    case Nil{}:
      Nil{}
    case ShiftedHyp{_, _, p} <> st:
      p <> Mac.extract_polys(st)

def Mac.accum_cofs(shs: List<&2, ShiftedHyp>, ws: List<&2, Rat>, +cofs: List<&2, List<&2, STerm>>) -> List<&2, List<&2, STerm>>:
  match shs ws:
    case Nil{} _:
      cofs
    case _ Nil{}:
      cofs
    case ShiftedHyp{+hidx, sm, _} <> st +w <> wt:
      +old = List2.get_default(List<&2, STerm>, cofs, hidx, Nil{})
      +cofs2 = Bool.pick2(List<&2, List<&2, STerm>>, Rat.is_zero(w),
        cofs,
        List2.set(List<&2, STerm>, cofs, hidx, SPoly.add(old, SPoly.term(w, sm))))
      Mac.accum_cofs(st, wt, cofs2)

def Mac.on_rref(mr: Maybe<&2, List<&2, Rat>>, +shs: List<&2, ShiftedHyp>, +m: Nat) -> Maybe<&2, List<&2, SExpr>>:
  match mr:
    case None{}:
      None{}
    case Some{ws}:
      Some{PolyVec.to_sexprs(Mac.accum_cofs(shs, ws, PolyVec.zeros(m)))}

def Mac.solve(+target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  +m = List.length(&2, List<&2, STerm>, hyps)
  +vs = SPoly.vars_many(hyps, SPoly.vars(target))
  +nv = List.length(&2, U32, vs)
  +base_shifts = {SMono.one() <> Mac.var_monos(vs) : List<&2, List<&2, U32>>}
  +shifts = Bool.pick2(List<&2, List<&2, U32>>,
    Bool.and(Nat.is_le(nv, 5n), Nat.is_le(m, 4n)),
    List.append(&2, List<&2, U32>, base_shifts, Mac.deg2_monos(vs)),
    base_shifts)
  +max_deg = Nat.max(Nat.add(SPoly.deg(target), 2n), 4n)
  +shs = List.take(&2, ShiftedHyp, Mac.build_shifted(hyps, 0n, shifts, max_deg), 80n)
  Mac.on_rref(rref_solve(Mac.extract_polys(shs), target), shs, m)

# --- 4d. Top-Level `solve_eq_cofactors` ---

def Eq.rref_on(mr: Maybe<&2, List<&2, Rat>>) -> Maybe<&2, List<&2, SExpr>>:
  match mr:
    case None{}:
      None{}
    case Some{ws}:
      Some{RatVec.to_sexprs(ws)}

def Eq.rref_stage(+target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  Eq.rref_on(rref_solve(hyps, target))

def Eq.stage4(prev: Maybe<&2, List<&2, SExpr>>, +target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  match prev:
    case Some{cs}:
      Some{cs}
    case None{}:
      Mac.solve(target, hyps)

def Eq.stage3(prev: Maybe<&2, List<&2, SExpr>>, +target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  match prev:
    case Some{cs}:
      Some{cs}
    case None{}:
      Eq.stage4(GB.solve(target, hyps), target, hyps)

def Eq.stage2(prev: Maybe<&2, List<&2, SExpr>>, +target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  match prev:
    case Some{cs}:
      Some{cs}
    case None{}:
      Eq.stage3(Subst.solve(target, hyps), target, hyps)

def Eq.solve_nonzero(is_z: Bool, +target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  match is_z:
    case True{}:
      Some{Nil{}}
    case False{}:
      Eq.verify(Eq.stage2(Eq.rref_stage(target, hyps), target, hyps), target, hyps)

def solve_eq_cofactors(+target: List<&2, STerm>, +hyps: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, SExpr>>:
  Eq.solve_nonzero(SPoly.is_zero(target), target, hyps)


# ----------------------------------------------------------------------------
# 5. Farkas / Positivstellensatz Inequality Certificate Finder
#    (`solve_le_farkas`, `solve_lt_farkas`, `solve_refute`)
# ----------------------------------------------------------------------------

type IneqRef is Data:
  RefLe{idx: Nat}
  RefLt{idx: Nat}
  RefSq{idx: Nat}

type ProdTerm is Data:
  ProdTerm{weight: Rat, factors: List<&2, IneqRef>, is_strict: Bool}

type AutoSq is Data:
  AutoSq{weight: Rat, base: SExpr}

type Cert is Data:
  Cert{
    k0: Rat,
    eq_cofactors: List<&2, SExpr>,
    le_weights: List<&2, Rat>,
    lt_weights: List<&2, Rat>,
    sq_weights: List<&2, Rat>,
    prod_terms: List<&2, ProdTerm>,
    auto_squares: List<&2, AutoSq>
  }

# --- 5a. Independent Soundness Verification (`Cert.verify`) ---

def Cert.sq_polys(sq_bases: List<&2, List<&2, STerm>>) -> List<&2, List<&2, STerm>>:
  match sq_bases:
    case Nil{}:
      Nil{}
    case +b <> bt:
      SPoly.mul(b, b) <> Cert.sq_polys(bt)

def Cert.eval_ref(r: IneqRef, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_polys: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, STerm>>:
  match r:
    case RefLe{i}:
      List.get(&2, List<&2, STerm>, le_hyps, i)
    case RefLt{i}:
      List.get(&2, List<&2, STerm>, lt_hyps, i)
    case RefSq{i}:
      List.get(&2, List<&2, STerm>, sq_polys, i)

def Cert.eval_factors.on(mp: Maybe<&2, List<&2, STerm>>, rest: Maybe<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, STerm>>:
  match mp rest:
    case Some{p} Some{q}:
      Some{SPoly.mul(p, q)}
    case _ _:
      None{}

def Cert.eval_factors(fs: List<&2, IneqRef>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_polys: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, STerm>>:
  match fs:
    case Nil{}:
      Some{SPoly.const(Rat.one())}
    case r <> rt:
      Cert.eval_factors.on(Cert.eval_ref(r, le_hyps, lt_hyps, sq_polys), Cert.eval_factors(rt, le_hyps, lt_hyps, sq_polys))

def Cert.ref_is_lt(r: IneqRef) -> Bool:
  match r:
    case RefLt{_}:
      True{}
    case _:
      False{}

def Cert.factors_all_lt(fs: List<&2, IneqRef>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case r <> Nil{}:
      Cert.ref_is_lt(r)
    case r <> (r2 <> rt):
      Bool.and(Cert.ref_is_lt(r), Cert.factors_all_lt(r2 <> rt))

def Cert.eval_prods.on(+w: Rat, mp: Maybe<&2, List<&2, STerm>>, rest: Maybe<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, STerm>>:
  match mp rest:
    case Some{p} Some{acc}:
      Some{SPoly.add(SPoly.scale(w, p), acc)}
    case _ _:
      None{}

def Cert.eval_prods(pts: List<&2, ProdTerm>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_polys: List<&2, List<&2, STerm>>) -> Maybe<&2, List<&2, STerm>>:
  match pts:
    case Nil{}:
      Some{Nil{}}
    case ProdTerm{+w, +fs, _} <> pt:
      Bool.pick2(Maybe<&2, List<&2, STerm>>,
        Rat.is_nonneg(w),
        Cert.eval_prods.on(w, Cert.eval_factors(fs, le_hyps, lt_hyps, sq_polys), Cert.eval_prods(pt, le_hyps, lt_hyps, sq_polys)),
        None{})

def Cert.prods_has_strict(pts: List<&2, ProdTerm>) -> Bool:
  match pts:
    case Nil{}:
      False{}
    case ProdTerm{w, fs, _} <> pt:
      Bool.or(Bool.and(Rat.is_pos(w), Cert.factors_all_lt(fs)), Cert.prods_has_strict(pt))

def Cert.eval_auto_sqs(asqs: List<&2, AutoSq>) -> Maybe<&2, List<&2, STerm>>:
  match asqs:
    case Nil{}:
      Some{Nil{}}
    case AutoSq{+w, base} <> at:
      +bp = SPoly.norm(base)
      +sq = SPoly.mul(bp, bp)
      Bool.pick2(Maybe<&2, List<&2, STerm>>,
        Rat.is_nonneg(w),
        Cert.eval_prods.on(w, Some{sq}, Cert.eval_auto_sqs(at)),
        None{})

def Cert.any_pos(ws: List<&2, Rat>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case w <> wt:
      Bool.or(Rat.is_pos(w), Cert.any_pos(wt))

def Cert.verify_sums(mp: Maybe<&2, List<&2, STerm>>, ma: Maybe<&2, List<&2, STerm>>, +base_sum: List<&2, STerm>, +target: List<&2, STerm>) -> Bool:
  match mp ma:
    case Some{pp} Some{ap}:
      SPoly.is_zero(SPoly.sub(target, SPoly.add(base_sum, SPoly.add(pp, ap))))
    case _ _:
      False{}

def Cert.verify(+cert: Cert, +target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>, +req_strict: Bool) -> Bool:
  Cert{+k0, +eq_cofs, +le_ws, +lt_ws, +sq_ws, +prods, +auto_sqs} = cert
  +sq_ps = Cert.sq_polys(sq_bases)
  +len_ok = Bool.and(
    Nat.is_eq(List.length(&2, SExpr, eq_cofs), List.length(&2, List<&2, STerm>, eq_hyps)),
    Bool.and(
      Nat.is_eq(List.length(&2, Rat, le_ws), List.length(&2, List<&2, STerm>, le_hyps)),
      Bool.and(
        Nat.is_eq(List.length(&2, Rat, lt_ws), List.length(&2, List<&2, STerm>, lt_hyps)),
        Nat.is_eq(List.length(&2, Rat, sq_ws), List.length(&2, List<&2, STerm>, sq_bases)))))
  +nn_ok = Bool.and(
    Rat.is_nonneg(k0),
    Bool.and(Row.all_nonneg(le_ws), Bool.and(Row.all_nonneg(lt_ws), Row.all_nonneg(sq_ws))))
  +has_st = Bool.or(Rat.is_pos(k0), Bool.or(Cert.any_pos(lt_ws), Cert.prods_has_strict(prods)))
  +st_ok = Bool.or(Bool.not(req_strict), has_st)
  +sum0 = SPoly.add(SPoly.const(k0),
            SPoly.add(SPoly.sexpr_lincomb(eq_hyps, eq_cofs),
              SPoly.add(SPoly.lincomb(le_hyps, le_ws),
                SPoly.add(SPoly.lincomb(lt_hyps, lt_ws),
                  SPoly.lincomb(sq_ps, sq_ws)))))
  +poly_ok = Cert.verify_sums(Cert.eval_prods(prods, le_hyps, lt_hyps, sq_ps), Cert.eval_auto_sqs(auto_sqs), sum0, target)
  Bool.and(len_ok, Bool.and(nn_ok, Bool.and(st_ok, poly_ok)))

# --- 5b. Column Specification & Decoding ---

type ColTag is Data:
  TagConst{}
  TagEqPos{idx: Nat, shift: List<&2, U32>}
  TagEqNeg{idx: Nat, shift: List<&2, U32>}
  TagLe{idx: Nat}
  TagLt{idx: Nat}
  TagSq{idx: Nat}
  TagProd{factors: List<&2, IneqRef>, is_strict: Bool}
  TagAutoSq{base: SExpr}

type ColSpec is Data:
  ColSpec{tag: ColTag, poly: List<&2, STerm>, is_strict: Bool}

type IneqAtom is Data:
  IneqAtom{ref: IneqRef, poly: List<&2, STerm>, is_strict: Bool}

def Col.polys(cols: List<&2, ColSpec>) -> List<&2, List<&2, STerm>>:
  match cols:
    case Nil{}:
      Nil{}
    case ColSpec{_, p, _} <> ct:
      p <> Col.polys(ct)

def Col.stricts(cols: List<&2, ColSpec>) -> List<&2, Bool>:
  match cols:
    case Nil{}:
      Nil{}
    case ColSpec{_, _, s} <> ct:
      s <> Col.stricts(ct)

def Col.mk_eq_cols(hyps: List<&2, List<&2, STerm>>, +idx: Nat, +shift: List<&2, U32>, +max_deg: Nat) -> List<&2, ColSpec>:
  match hyps:
    case Nil{}:
      Nil{}
    case h <> ht:
      +sp = SPoly.mul_term(Rat.one(), shift, h)
      +rest = Col.mk_eq_cols(ht, Nat.add(idx, 1n), shift, max_deg)
      Bool.pick2(List<&2, ColSpec>,
        Bool.and(Bool.not(SPoly.is_zero(sp)), Nat.is_le(SPoly.deg(sp), max_deg)),
        ColSpec{TagEqPos{idx, shift}, sp, False{}} <> (ColSpec{TagEqNeg{idx, shift}, SPoly.neg(sp), False{}} <> rest),
        rest)

def Col.mk_eq_shifted(shifts: List<&2, List<&2, U32>>, +eq_hyps: List<&2, List<&2, STerm>>, +max_deg: Nat) -> List<&2, ColSpec>:
  match shifts:
    case Nil{}:
      Nil{}
    case sm <> st:
      List.append(&2, ColSpec, Col.mk_eq_cols(eq_hyps, 0n, sm, max_deg), Col.mk_eq_shifted(st, eq_hyps, max_deg))

def Col.mk_le_cols(hyps: List<&2, List<&2, STerm>>, +idx: Nat) -> List<&2, ColSpec>:
  match hyps:
    case Nil{}:
      Nil{}
    case h <> ht:
      ColSpec{TagLe{idx}, h, False{}} <> Col.mk_le_cols(ht, Nat.add(idx, 1n))

def Col.mk_lt_cols(hyps: List<&2, List<&2, STerm>>, +idx: Nat) -> List<&2, ColSpec>:
  match hyps:
    case Nil{}:
      Nil{}
    case h <> ht:
      ColSpec{TagLt{idx}, h, True{}} <> Col.mk_lt_cols(ht, Nat.add(idx, 1n))

def Col.mk_sq_cols(bases: List<&2, List<&2, STerm>>, +idx: Nat) -> List<&2, ColSpec>:
  match bases:
    case Nil{}:
      Nil{}
    case +b <> bt:
      ColSpec{TagSq{idx}, SPoly.mul(b, b), False{}} <> Col.mk_sq_cols(bt, Nat.add(idx, 1n))

def Col.mk_le_atoms(hyps: List<&2, List<&2, STerm>>, +idx: Nat) -> List<&2, IneqAtom>:
  match hyps:
    case Nil{}:
      Nil{}
    case +h <> ht:
      +rest = Col.mk_le_atoms(ht, Nat.add(idx, 1n))
      Bool.pick2(List<&2, IneqAtom>,
        SPoly.is_zero(h),
        rest,
        IneqAtom{RefLe{idx}, h, False{}} <> rest)

def Col.mk_lt_atoms(hyps: List<&2, List<&2, STerm>>, +idx: Nat) -> List<&2, IneqAtom>:
  match hyps:
    case Nil{}:
      Nil{}
    case +h <> ht:
      +rest = Col.mk_lt_atoms(ht, Nat.add(idx, 1n))
      Bool.pick2(List<&2, IneqAtom>,
        SPoly.is_zero(h),
        rest,
        IneqAtom{RefLt{idx}, h, True{}} <> rest)

def Col.pair_with(+a: IneqAtom, bs: List<&2, IneqAtom>, +max_deg: Nat) -> List<&2, ColSpec>:
  match a bs:
    case _ Nil{}:
      Nil{}
    case IneqAtom{+ra, +pa, +sa} IneqAtom{rb, pb, sb} <> bt:
      +prod = SPoly.mul(pa, pb)
      +st = Bool.and(sa, sb)
      +rest = Col.pair_with(IneqAtom{ra, pa, sa}, bt, max_deg)
      Bool.pick2(List<&2, ColSpec>,
        Bool.and(Bool.not(SPoly.is_zero(prod)), Nat.is_le(SPoly.deg(prod), max_deg)),
        ColSpec{TagProd{ra <> (rb <> Nil{}), st}, prod, st} <> rest,
        rest)

def Col.prod2(atoms: List<&2, IneqAtom>, +max_deg: Nat) -> List<&2, ColSpec>:
  match atoms:
    case Nil{}:
      Nil{}
    case +a <> +at:
      List.append(&2, ColSpec, Col.pair_with(a, a <> at, max_deg), Col.prod2(at, max_deg))

def Col.triple_with_ab(+a: IneqAtom, +b: IneqAtom, cs: List<&2, IneqAtom>, +max_deg: Nat) -> List<&2, ColSpec>:
  match a b cs:
    case _ _ Nil{}:
      Nil{}
    case IneqAtom{+ra, +pa, +sa} IneqAtom{+rb, +pb, +sb} IneqAtom{rc, pc, sc} <> ct:
      +prod = SPoly.mul(SPoly.mul(pa, pb), pc)
      +st = Bool.and(sa, Bool.and(sb, sc))
      +rest = Col.triple_with_ab(IneqAtom{ra, pa, sa}, IneqAtom{rb, pb, sb}, ct, max_deg)
      Bool.pick2(List<&2, ColSpec>,
        Bool.and(Bool.not(SPoly.is_zero(prod)), Nat.is_le(SPoly.deg(prod), max_deg)),
        ColSpec{TagProd{ra <> (rb <> (rc <> Nil{})), st}, prod, st} <> rest,
        rest)

def Col.triple_with_a(+a: IneqAtom, bs: List<&2, IneqAtom>, +max_deg: Nat) -> List<&2, ColSpec>:
  match bs:
    case Nil{}:
      Nil{}
    case +b <> +bt:
      List.append(&2, ColSpec, Col.triple_with_ab(a, b, b <> bt, max_deg), Col.triple_with_a(a, bt, max_deg))

def Col.prod3(atoms: List<&2, IneqAtom>, +max_deg: Nat) -> List<&2, ColSpec>:
  match atoms:
    case Nil{}:
      Nil{}
    case +a <> +at:
      List.append(&2, ColSpec, Col.triple_with_a(a, a <> at, max_deg), Col.prod3(at, max_deg))

def Col.auto_sq_spec(+base: SExpr) -> ColSpec:
  +p = SPoly.norm(base)
  ColSpec{TagAutoSq{base}, SPoly.mul(p, p), False{}}

def Col.auto_sq_vars(vs: List<&2, U32>) -> List<&2, ColSpec>:
  match vs:
    case Nil{}:
      Nil{}
    case +v <> vt:
      +c1 = Col.auto_sq_spec(SV{v})
      +c2 = Col.auto_sq_spec(SSub{SV{v}, SC{Rat.one()}})
      +c3 = Col.auto_sq_spec(SAdd{SV{v}, SC{Rat.one()}})
      c1 <> (c2 <> (c3 <> Col.auto_sq_vars(vt)))

def Col.auto_sq_pairs_with(+v1: U32, vs: List<&2, U32>) -> List<&2, ColSpec>:
  match vs:
    case Nil{}:
      Nil{}
    case +v2 <> vt:
      +c1 = Col.auto_sq_spec(SSub{SV{v1}, SV{v2}})
      +c2 = Col.auto_sq_spec(SAdd{SV{v1}, SV{v2}})
      c1 <> (c2 <> Col.auto_sq_pairs_with(v1, vt))

def Col.auto_sq_pairs(vs: List<&2, U32>) -> List<&2, ColSpec>:
  match vs:
    case Nil{}:
      Nil{}
    case +v1 <> +vt:
      List.append(&2, ColSpec, Col.auto_sq_pairs_with(v1, vt), Col.auto_sq_pairs(vt))

def Col.auto_sqs(+vs: List<&2, U32>) -> List<&2, ColSpec>:
  +base = Col.auto_sq_vars(vs)
  Bool.pick2(List<&2, ColSpec>,
    Nat.is_le(List.length(&2, U32, vs), 6n),
    List.append(&2, ColSpec, base, Col.auto_sq_pairs(vs)),
    base)

# Accumulate Simplex weights back into a structured `Cert`

type CertAcc is Data:
  CertAcc{
    k0: Rat,
    eq_ps: List<&2, List<&2, STerm>>,
    le_ws: List<&2, Rat>,
    lt_ws: List<&2, Rat>,
    sq_ws: List<&2, Rat>,
    prods: List<&2, ProdTerm>,
    auto_sqs: List<&2, AutoSq>
  }

def Cert.acc_one(tag: ColTag, +w: Rat, acc: CertAcc) -> CertAcc:
  match tag acc:
    case TagConst{} CertAcc{+k0, +eq_ps, +le_ws, +lt_ws, +sq_ws, +prods, +auto_sqs}:
      CertAcc{Rat.add(k0, w), eq_ps, le_ws, lt_ws, sq_ws, prods, auto_sqs}
    case TagEqPos{+i, sm} CertAcc{+k0, +eq_ps, +le_ws, +lt_ws, +sq_ws, +prods, +auto_sqs}:
      +old = List2.get_default(List<&2, STerm>, eq_ps, i, Nil{})
      CertAcc{k0, List2.set(List<&2, STerm>, eq_ps, i, SPoly.add(old, SPoly.term(w, sm))), le_ws, lt_ws, sq_ws, prods, auto_sqs}
    case TagEqNeg{+i, sm} CertAcc{+k0, +eq_ps, +le_ws, +lt_ws, +sq_ws, +prods, +auto_sqs}:
      +old = List2.get_default(List<&2, STerm>, eq_ps, i, Nil{})
      CertAcc{k0, List2.set(List<&2, STerm>, eq_ps, i, SPoly.sub(old, SPoly.term(w, sm))), le_ws, lt_ws, sq_ws, prods, auto_sqs}
    case TagLe{+j} CertAcc{+k0, +eq_ps, +le_ws, +lt_ws, +sq_ws, +prods, +auto_sqs}:
      +old = List2.get_default(Rat, le_ws, j, Rat.zero())
      CertAcc{k0, eq_ps, List2.set(Rat, le_ws, j, Rat.add(old, w)), lt_ws, sq_ws, prods, auto_sqs}
    case TagLt{+k} CertAcc{+k0, +eq_ps, +le_ws, +lt_ws, +sq_ws, +prods, +auto_sqs}:
      +old = List2.get_default(Rat, lt_ws, k, Rat.zero())
      CertAcc{k0, eq_ps, le_ws, List2.set(Rat, lt_ws, k, Rat.add(old, w)), sq_ws, prods, auto_sqs}
    case TagSq{+m} CertAcc{+k0, +eq_ps, +le_ws, +lt_ws, +sq_ws, +prods, +auto_sqs}:
      +old = List2.get_default(Rat, sq_ws, m, Rat.zero())
      CertAcc{k0, eq_ps, le_ws, lt_ws, List2.set(Rat, sq_ws, m, Rat.add(old, w)), prods, auto_sqs}
    case TagProd{fs, st} CertAcc{+k0, +eq_ps, +le_ws, +lt_ws, +sq_ws, +prods, +auto_sqs}:
      CertAcc{k0, eq_ps, le_ws, lt_ws, sq_ws, ProdTerm{w, fs, st} <> prods, auto_sqs}
    case TagAutoSq{base} CertAcc{+k0, +eq_ps, +le_ws, +lt_ws, +sq_ws, +prods, +auto_sqs}:
      CertAcc{k0, eq_ps, le_ws, lt_ws, sq_ws, prods, AutoSq{w, base} <> auto_sqs}

def Cert.acc_step(tag: ColTag, +w: Rat, +acc: CertAcc) -> CertAcc:
  match w:
    case Rat{0n, _, _}:
      acc
    case _:
      Cert.acc_one(tag, w, acc)

def Cert.decode_go(cols: List<&2, ColSpec>, ws: List<&2, Rat>, acc: CertAcc) -> CertAcc:
  match cols ws:
    case Nil{} _:
      acc
    case _ Nil{}:
      acc
    case ColSpec{tag, _, _} <> ct w <> wt:
      Cert.decode_go(ct, wt, Cert.acc_step(tag, w, acc))

def Cert.finalize(acc: CertAcc) -> Cert:
  CertAcc{k0, eq_ps, le_ws, lt_ws, sq_ws, prods, auto_sqs} = acc
  Cert{
    k0,
    PolyVec.to_sexprs(eq_ps),
    le_ws,
    lt_ws,
    sq_ws,
    List.reverse(&2, ProdTerm, prods),
    List.reverse(&2, AutoSq, auto_sqs)
  }

def Cert.empty_acc(neq: Nat, nle: Nat, nlt: Nat, nsq: Nat) -> CertAcc:
  CertAcc{Rat.zero(), PolyVec.zeros(neq), Row.zeros(nle), Row.zeros(nlt), Row.zeros(nsq), Nil{}, Nil{}}

def Cert.decode(cols: List<&2, ColSpec>, ws: List<&2, Rat>, neq: Nat, nle: Nat, nlt: Nat, nsq: Nat) -> Cert:
  Cert.finalize(Cert.decode_go(cols, ws, Cert.empty_acc(neq, nle, nlt, nsq)))

def Cert.decode_and_verify(mws: Maybe<&2, List<&2, Rat>>, +cols: List<&2, ColSpec>, +target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>, +req_strict: Bool) -> Maybe<&2, Cert>:
  match mws:
    case None{}:
      None{}
    case Some{ws}:
      +neq = List.length(&2, List<&2, STerm>, eq_hyps)
      +nle = List.length(&2, List<&2, STerm>, le_hyps)
      +nlt = List.length(&2, List<&2, STerm>, lt_hyps)
      +nsq = List.length(&2, List<&2, STerm>, sq_bases)
      +cert = Cert.decode(cols, ws, neq, nle, nlt, nsq)
      Bool.pick2(Maybe<&2, Cert>,
        Cert.verify(cert, target, eq_hyps, le_hyps, lt_hyps, sq_bases, req_strict),
        Some{cert},
        None{})

# --- 5c. Tiered Farkas Column Builders ---

def Farkas.tier1_cols(+include_const: Bool, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> List<&2, ColSpec>:
  +body = List.append(&2, ColSpec, Col.mk_eq_cols(eq_hyps, 0n, Nil{}, 16n),
            List.append(&2, ColSpec, Col.mk_le_cols(le_hyps, 0n),
              List.append(&2, ColSpec, Col.mk_lt_cols(lt_hyps, 0n),
                Col.mk_sq_cols(sq_bases, 0n))))
  Bool.pick2(List<&2, ColSpec>,
    include_const,
    ColSpec{TagConst{}, SPoly.const(Rat.one()), True{}} <> body,
    body)

def Farkas.all_vars(+target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> List<&2, U32>:
  SPoly.vars_many(sq_bases,
    SPoly.vars_many(lt_hyps,
      SPoly.vars_many(le_hyps,
        SPoly.vars_many(eq_hyps, SPoly.vars(target)))))

def Farkas.tier2a_extra(+target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> List<&2, ColSpec>:
  +vs = Farkas.all_vars(target, eq_hyps, le_hyps, lt_hyps, sq_bases)
  +atoms = List.append(&2, IneqAtom, Col.mk_le_atoms(le_hyps, 0n), Col.mk_lt_atoms(lt_hyps, 0n))
  +max_deg = Nat.max(Nat.add(SPoly.deg(target), 2n), 4n)
  +p2 = List.take(&2, ColSpec, Col.prod2(atoms, max_deg), 60n)
  +eq_v = List.take(&2, ColSpec, Col.mk_eq_shifted(Mac.var_monos(vs), eq_hyps, max_deg), 48n)
  List.append(&2, ColSpec, p2, eq_v)

def Farkas.tier2b_extra(+target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> List<&2, ColSpec>:
  +vs = Farkas.all_vars(target, eq_hyps, le_hyps, lt_hyps, sq_bases)
  +atoms = List.append(&2, IneqAtom, Col.mk_le_atoms(le_hyps, 0n), Col.mk_lt_atoms(lt_hyps, 0n))
  +max_deg = Nat.max(Nat.add(SPoly.deg(target), 2n), 5n)
  +p3 = Bool.pick2(List<&2, ColSpec>,
    Nat.is_le(List.length(&2, IneqAtom, atoms), 8n),
    List.take(&2, ColSpec, Col.prod3(atoms, max_deg), 40n),
    Nil{})
  +asqs = List.take(&2, ColSpec, Col.auto_sqs(vs), 48n)
  List.append(&2, ColSpec, asqs, p3)

def Farkas.run_cols(+cols: List<&2, ColSpec>, +target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>, +req_strict: Bool) -> Maybe<&2, Cert>:
  +ps = Col.polys(cols)
  +st = Col.stricts(cols)
  Cert.decode_and_verify(simplex_solve(ps, st, target, req_strict), cols, target, eq_hyps, le_hyps, lt_hyps, sq_bases, req_strict)

def Farkas.try_const_fast(+target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>, +req_strict: Bool) -> Maybe<&2, Cert>:
  match target:
    case Nil{}:
      +neq = List.length(&2, List<&2, STerm>, eq_hyps)
      +nle = List.length(&2, List<&2, STerm>, le_hyps)
      +nlt = List.length(&2, List<&2, STerm>, lt_hyps)
      +nsq = List.length(&2, List<&2, STerm>, sq_bases)
      Bool.pick2(Maybe<&2, Cert>,
        req_strict,
        None{},
        Some{Cert{Rat.zero(), PolyVec.to_sexprs(PolyVec.zeros(neq)), Row.zeros(nle), Row.zeros(nlt), Row.zeros(nsq), Nil{}, Nil{}}})
    case STerm{+c, Nil{}} <> Nil{}:
      +neq = List.length(&2, List<&2, STerm>, eq_hyps)
      +nle = List.length(&2, List<&2, STerm>, le_hyps)
      +nlt = List.length(&2, List<&2, STerm>, lt_hyps)
      +nsq = List.length(&2, List<&2, STerm>, sq_bases)
      +ok = Bool.pick2(Bool, req_strict, Rat.is_pos(c), Rat.is_nonneg(c))
      Bool.pick2(Maybe<&2, Cert>,
        ok,
        Some{Cert{c, PolyVec.to_sexprs(PolyVec.zeros(neq)), Row.zeros(nle), Row.zeros(nlt), Row.zeros(nsq), Nil{}, Nil{}}},
        None{})
    case _:
      None{}

def Farkas.stage3(prev: Maybe<&2, Cert>, +t2a_cols: List<&2, ColSpec>, +target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>, +req_strict: Bool) -> Maybe<&2, Cert>:
  match prev:
    case Some{c}:
      Some{c}
    case None{}:
      +extra2b = Farkas.tier2b_extra(target, eq_hyps, le_hyps, lt_hyps, sq_bases)
      +cols2b = List.take(&2, ColSpec, List.append(&2, ColSpec, t2a_cols, extra2b), 160n)
      Farkas.run_cols(cols2b, target, eq_hyps, le_hyps, lt_hyps, sq_bases, req_strict)

def Farkas.stage2(prev: Maybe<&2, Cert>, +t1_cols: List<&2, ColSpec>, +target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>, +req_strict: Bool) -> Maybe<&2, Cert>:
  match prev:
    case Some{c}:
      Some{c}
    case None{}:
      +extra2a = Farkas.tier2a_extra(target, eq_hyps, le_hyps, lt_hyps, sq_bases)
      +cols2a = List.take(&2, ColSpec, List.append(&2, ColSpec, t1_cols, extra2a), 160n)
      Farkas.stage3(Farkas.run_cols(cols2a, target, eq_hyps, le_hyps, lt_hyps, sq_bases, req_strict), cols2a, target, eq_hyps, le_hyps, lt_hyps, sq_bases, req_strict)

def Farkas.stage1(prev: Maybe<&2, Cert>, +target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>, +req_strict: Bool) -> Maybe<&2, Cert>:
  match prev:
    case Some{c}:
      Some{c}
    case None{}:
      +t1 = Farkas.tier1_cols(True{}, eq_hyps, le_hyps, lt_hyps, sq_bases)
      Farkas.stage2(Farkas.run_cols(t1, target, eq_hyps, le_hyps, lt_hyps, sq_bases, req_strict), t1, target, eq_hyps, le_hyps, lt_hyps, sq_bases, req_strict)

def solve_le_farkas(+target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  Farkas.stage1(Farkas.try_const_fast(target, eq_hyps, le_hyps, lt_hyps, sq_bases, False{}), target, eq_hyps, le_hyps, lt_hyps, sq_bases, False{})

def solve_lt_farkas(+target: List<&2, STerm>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  Farkas.stage1(Farkas.try_const_fast(target, eq_hyps, le_hyps, lt_hyps, sq_bases, True{}), target, eq_hyps, le_hyps, lt_hyps, sq_bases, True{})

# --- 5d. Homogeneous Scaling Farkas Refutation (`solve_refute`) ---
# Finds a strictly positive certificate summing to `0`:
#   0 = k0 + Σ c_i·eq_i + Σ w_j·le_j + Σ z_k·lt_k + Σ u_m·sq_m² + Σ prods + Σ auto_sqs
# By scale invariance, either `k0` can be fixed to `1` (solving RHS = -1) or
# some strict column `s` can be fixed to `1` (solving RHS = -col_s.poly)!

def Refute.decode_with_k0(mws: Maybe<&2, List<&2, Rat>>, +cols: List<&2, ColSpec>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  match mws:
    case None{}:
      None{}
    case Some{ws}:
      +neq = List.length(&2, List<&2, STerm>, eq_hyps)
      +nle = List.length(&2, List<&2, STerm>, le_hyps)
      +nlt = List.length(&2, List<&2, STerm>, lt_hyps)
      +nsq = List.length(&2, List<&2, STerm>, sq_bases)
      +acc0 = Cert.empty_acc(neq, nle, nlt, nsq)
      +acc1 = Cert.acc_one(TagConst{}, Rat.one(), acc0)
      +cert = Cert.finalize(Cert.decode_go(cols, ws, acc1))
      Bool.pick2(Maybe<&2, Cert>,
        Cert.verify(cert, Nil{}, eq_hyps, le_hyps, lt_hyps, sq_bases, True{}),
        Some{cert},
        None{})

def Refute.decode_with_pinned(mws: Maybe<&2, List<&2, Rat>>, +cols: List<&2, ColSpec>, +pinned_idx: Nat, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  match mws:
    case None{}:
      None{}
    case Some{+ws}:
      +ws2 = List2.set(Rat, ws, pinned_idx, Rat.add(Row.get(ws, pinned_idx), Rat.one()))
      Cert.decode_and_verify(Some{ws2}, cols, Nil{}, eq_hyps, le_hyps, lt_hyps, sq_bases, True{})

def Refute.try_k0(+cols_no_const: List<&2, ColSpec>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  +ps = Col.polys(cols_no_const)
  +st = Col.stricts(cols_no_const)
  +rhs = SPoly.const(Rat.neg(Rat.one()))
  Refute.decode_with_k0(simplex_solve(ps, st, rhs, False{}), cols_no_const, eq_hyps, le_hyps, lt_hyps, sq_bases)

def Refute.try_pin_if(is_st: Bool, +idx: Nat, +p: List<&2, STerm>, +cols: List<&2, ColSpec>, +ps: List<&2, List<&2, STerm>>, +st: List<&2, Bool>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  match is_st:
    case False{}:
      None{}
    case True{}:
      Refute.decode_with_pinned(simplex_solve(ps, st, SPoly.neg(p), False{}), cols, idx, eq_hyps, le_hyps, lt_hyps, sq_bases)

type RefuteScanStep is Data:
  RSWin{cert: Cert}
  RSDone{}
  RSCont{scan: List<&2, ColSpec>, idx: Nat}

def Refute.scan_on_res(mc: Maybe<&2, Cert>, rest: List<&2, ColSpec>, next_idx: Nat) -> RefuteScanStep:
  match mc:
    case Some{cert}:
      RSWin{cert}
    case None{}:
      RSCont{rest, next_idx}

def Refute.scan_step(scan: List<&2, ColSpec>, +idx: Nat, +cols: List<&2, ColSpec>, +ps: List<&2, List<&2, STerm>>, +st: List<&2, Bool>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> RefuteScanStep:
  match scan:
    case Nil{}:
      RSDone{}
    case ColSpec{_, p, is_st} <> rest:
      Refute.scan_on_res(
        Refute.try_pin_if(is_st, idx, p, cols, ps, st, eq_hyps, le_hyps, lt_hyps, sq_bases),
        rest, Nat.add(idx, 1n))

def Refute.scan_loop(fuel: Nat, step: RefuteScanStep, +cols: List<&2, ColSpec>, +ps: List<&2, List<&2, STerm>>, +st: List<&2, Bool>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  match fuel step:
    case 0n RSWin{c}:
      Some{c}
    case 0n _:
      None{}
    case 1n+_ RSWin{c}:
      Some{c}
    case 1n+_ RSDone{}:
      None{}
    case 1n+g RSCont{scan, idx}:
      Refute.scan_loop(g, Refute.scan_step(scan, idx, cols, ps, st, eq_hyps, le_hyps, lt_hyps, sq_bases), cols, ps, st, eq_hyps, le_hyps, lt_hyps, sq_bases)

def Refute.try_tier_on_k0(mk0: Maybe<&2, Cert>, +cols_no_const: List<&2, ColSpec>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  match mk0:
    case Some{c}:
      Some{c}
    case None{}:
      +cols_all = {ColSpec{TagConst{}, SPoly.const(Rat.one()), True{}} <> cols_no_const : List<&2, ColSpec>}
      +ps = Col.polys(cols_all)
      +st = Col.stricts(cols_all)
      +fuel = Nat.add(1n, List.length(&2, ColSpec, cols_no_const))
      Refute.scan_loop(fuel, RSCont{cols_no_const, 1n}, cols_all, ps, st, eq_hyps, le_hyps, lt_hyps, sq_bases)

def Refute.try_tier(+cols_no_const: List<&2, ColSpec>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  Refute.try_tier_on_k0(Refute.try_k0(cols_no_const, eq_hyps, le_hyps, lt_hyps, sq_bases), cols_no_const, eq_hyps, le_hyps, lt_hyps, sq_bases)

def Refute.find_zero_lt(lt_hyps: List<&2, List<&2, STerm>>, +idx: Nat) -> Maybe<&2, Nat>:
  match lt_hyps:
    case Nil{}:
      None{}
    case h <> ht:
      Bool.pick2(Maybe<&2, Nat>,
        SPoly.is_zero(h),
        Some{idx},
        Refute.find_zero_lt(ht, Nat.add(idx, 1n)))

def Refute.zero_lt_cert(mi: Maybe<&2, Nat>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  match mi:
    case None{}:
      None{}
    case Some{i}:
      +neq = List.length(&2, List<&2, STerm>, eq_hyps)
      +nle = List.length(&2, List<&2, STerm>, le_hyps)
      +nlt = List.length(&2, List<&2, STerm>, lt_hyps)
      +nsq = List.length(&2, List<&2, STerm>, sq_bases)
      +lt_ws = List2.set(Rat, Row.zeros(nlt), i, Rat.one())
      Some{Cert{Rat.zero(), PolyVec.to_sexprs(PolyVec.zeros(neq)), Row.zeros(nle), lt_ws, Row.zeros(nsq), Nil{}, Nil{}}}

def Refute.stage3(prev: Maybe<&2, Cert>, +t2a_nc: List<&2, ColSpec>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  match prev:
    case Some{c}:
      Some{c}
    case None{}:
      +extra2b = Farkas.tier2b_extra(Nil{}, eq_hyps, le_hyps, lt_hyps, sq_bases)
      +cols2b = List.take(&2, ColSpec, List.append(&2, ColSpec, t2a_nc, extra2b), 159n)
      Refute.try_tier(cols2b, eq_hyps, le_hyps, lt_hyps, sq_bases)

def Refute.stage2(prev: Maybe<&2, Cert>, +t1_nc: List<&2, ColSpec>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  match prev:
    case Some{c}:
      Some{c}
    case None{}:
      +extra2a = Farkas.tier2a_extra(Nil{}, eq_hyps, le_hyps, lt_hyps, sq_bases)
      +cols2a = List.take(&2, ColSpec, List.append(&2, ColSpec, t1_nc, extra2a), 159n)
      Refute.stage3(Refute.try_tier(cols2a, eq_hyps, le_hyps, lt_hyps, sq_bases), cols2a, eq_hyps, le_hyps, lt_hyps, sq_bases)

def Refute.stage1(prev: Maybe<&2, Cert>, +eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  match prev:
    case Some{c}:
      Some{c}
    case None{}:
      +t1_nc = Farkas.tier1_cols(False{}, eq_hyps, le_hyps, lt_hyps, sq_bases)
      Refute.stage2(Refute.try_tier(t1_nc, eq_hyps, le_hyps, lt_hyps, sq_bases), t1_nc, eq_hyps, le_hyps, lt_hyps, sq_bases)

def solve_refute(+eq_hyps: List<&2, List<&2, STerm>>, +le_hyps: List<&2, List<&2, STerm>>, +lt_hyps: List<&2, List<&2, STerm>>, +sq_bases: List<&2, List<&2, STerm>>) -> Maybe<&2, Cert>:
  Refute.stage1(Refute.zero_lt_cert(Refute.find_zero_lt(lt_hyps, 0n), eq_hyps, le_hyps, lt_hyps, sq_bases), eq_hyps, le_hyps, lt_hyps, sq_bases)

# ----------------------------------------------------------------------------
# 6. Human-Readable Formatters (`SExpr.show`, `SPoly.show`, `Cert.show`)
# ----------------------------------------------------------------------------

def SExpr.show(e: SExpr) -> String:
  match e:
    case SC{r}:
      Rat.show(r)
    case SV{id}:
      "v" ++ U32.show(id)
    case SAdd{a, b}:
      "(" ++ SExpr.show(a) ++ " + " ++ SExpr.show(b) ++ ")"
    case SSub{a, b}:
      "(" ++ SExpr.show(a) ++ " - " ++ SExpr.show(b) ++ ")"
    case SNeg{a}:
      "(-" ++ SExpr.show(a) ++ ")"
    case SMul{a, b}:
      "(" ++ SExpr.show(a) ++ " * " ++ SExpr.show(b) ++ ")"

def SPoly.show(p: List<&2, STerm>) -> String:
  SExpr.show(SPoly.to_sexpr(p))

def IneqRef.show(r: IneqRef) -> String:
  match r:
    case RefLe{i}:
      "le[" ++ Nat.show(i) ++ "]"
    case RefLt{i}:
      "lt[" ++ Nat.show(i) ++ "]"
    case RefSq{i}:
      "sq[" ++ Nat.show(i) ++ "]"

def ProdTerm.show(pt: ProdTerm) -> String:
  match pt:
    case ProdTerm{w, fs, st}:
      Rat.show(w) ++ "*" ++ List.show(~&2, ~IneqRef, ~IneqRef.show, fs) ++ Bool.pick2(String, st, "(>0)", "(>=0)")

def AutoSq.show(a: AutoSq) -> String:
  match a:
    case AutoSq{w, b}:
      Rat.show(w) ++ "*(" ++ SExpr.show(b) ++ ")^2"

def Cert.show(c: Cert) -> String:
  match c:
    case Cert{k0, eq_cofs, le_ws, lt_ws, sq_ws, prods, auto_sqs}:
      "Cert{k0=" ++ Rat.show(k0)
        ++ ", eq=" ++ List.show(~&2, ~SExpr, ~SExpr.show, eq_cofs)
        ++ ", le=" ++ List.show(~&2, ~Rat, ~Rat.show, le_ws)
        ++ ", lt=" ++ List.show(~&2, ~Rat, ~Rat.show, lt_ws)
        ++ ", sq=" ++ List.show(~&2, ~Rat, ~Rat.show, sq_ws)
        ++ ", prod=" ++ List.show(~&2, ~ProdTerm, ~ProdTerm.show, prods)
        ++ ", auto_sq=" ++ List.show(~&2, ~AutoSq, ~AutoSq.show, auto_sqs)
        ++ "}"

