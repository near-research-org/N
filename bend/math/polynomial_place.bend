import Base
import ../volume/power_basis.bend as P
import ./local.bend as L
import ./rational.bend as Q

# Constant coefficient first. The implicit leading coefficient is
# zero for a coordinate row and one for its defining polynomial.
def horner(a: P.Row,+t: Q.Q,c: Q.Q) -> Q.Q:
  match a:
    case Nil{}: c
    case x <> xs: Q.add(x,Q.mul(t,horner(xs,t,c)))

def eval(a: P.Row,t: Q.Q) -> Q.Q: horner(a,t,Q.natural(0n))
def monic(f: P.Row,t: Q.Q) -> Q.Q: horner(f,t,Q.natural(1n))

def slope(a: P.Row,+t: Q.Q,+i: Nat) -> Q.Q:
  match a:
    case Nil{}: Q.natural(i)
    case x <> xs: Q.add(Q.mul(Q.natural(i),x),Q.mul(t,slope(xs,t,1n+i)))

def derivative(f: P.Row,t: Q.Q) -> Q.Q:
  match f:
    case Nil{}: Q.natural(0n)
    case _ <> xs: slope(xs,t,1n)

# The place interpretation assumes p = 2+r is prime. Compare orders
# before cancellation, with a separate branch for exact zero.
def at_least(+x: Q.Q,+r: Nat,n: Nat) -> Bool:
  Q.zero_test(x) || Nat.is_le(Nat.add(n,L.order(L.denominator(x),r)),L.order(L.numerator(x),r))

def integral(f: P.Row,+r: Nat) -> Bool:
  match f:
    case Nil{}: True{}
    case x <> xs: at_least(x,r,0n) && integral(xs,r)

def nonzero_unit(z: Bool,+x: Q.Q,+r: Nat) -> Bool:
  match z:
    case True{}: False{}
    case False{}:
      +a = L.order(L.numerator(x),r)
      +b = L.order(L.denominator(x),r)
      Nat.is_le(a,b) && Nat.is_le(b,a)

def unit(+x: Q.Q,r: Nat) -> Bool: nonzero_unit(Q.zero_test(x),x,r)

def check(+f: P.Row,+r: Nat,+t: Q.Q,+n: Nat) -> Bool:
  Nat.is_le(1n,n) && integral(f,r) && at_least(t,r,0n) &&
    at_least(monic(f,t),r,n) && unit(derivative(f,t),r)

def Root(f: P.Row,r: Nat,t: Q.Q,n: Nat) -> Type:
  {check(f,r,t,n) == True{} : Bool}

def plus() -> Root(P.quad(),1n,Q.natural(221n),6n): {==}
def minus() -> Root(P.quad(),1n,Q.neg(Q.natural(221n)),6n): {==}
def cubic() -> Root(P.cube(),3n,Q.natural(53n),3n): {==}

def select(ok: Bool,x: Maybe<Q.Q>,y: Maybe<Q.Q>) -> Maybe<Q.Q>:
  match ok:
    case True{}: x
    case False{}: y

# Try each digit by adding p^n. None records a failed search.
def digit(count: Nat,+f: P.Row,+r: Nat,+t: Q.Q,+stride: Q.Q,+n: Nat) -> Maybe<Q.Q>:
  match count:
    case 0n: None{}
    case 1n+k:
      select(at_least(monic(f,t),r,1n+n),Some{t},digit(k,f,r,Q.add(t,stride),stride,n))

# Recheck the full certificate at the seed and every returned root.
def refine(steps: Nat,+f: P.Row,+r: Nat,x: Maybe<Q.Q>,+stride: Q.Q,+n: Nat) -> Maybe<Q.Q>:
  match steps x:
    case _ None{}: None{}
    case 0n Some{+t}: select(check(f,r,t,n),Some{t},None{})
    case 1n+k Some{+t}:
      select(check(f,r,t,n),
        refine(k,f,r,digit(2n+r,f,r,t,stride,n),Q.mul(stride,Q.natural(2n+r)),1n+n),None{})

def lift(f: P.Row,+r: Nat,t: Q.Q,steps: Nat) -> Maybe<Q.Q>:
  refine(steps,f,r,Some{t},Q.natural(2n+r),1n)

def found(x: Maybe<Q.Q>,y: Q.Q) -> Type:
  match x:
    case None{}: {False{} == True{} : Bool}
    case Some{t}: Q.same(t,y)

def lifted() -> found(lift(P.quad(),1n,Q.natural(2n),5n),Q.natural(221n)): {==}
def lifted_cube() -> found(lift(P.cube(),3n,Q.natural(3n),2n),Q.natural(53n)): {==}
def singular() -> {lift(P.quad(),0n,Q.natural(0n),1n) == None{} : Maybe<Q.Q>}: {==}

# At 3, 3/6 is integral even though its denominator is divisible by 3.
def exact() -> Root([Q.neg(Q.unit(1n))],1n,Q.frac(3n,0n,5n),8n): {==}
def nonintegral() -> {check([Q.neg(Q.unit(2n))],1n,Q.unit(2n),1n) == False{} : Bool}: {==}
def insufficient() -> {check(P.quad(),1n,Q.natural(221n),7n) == False{} : Bool}: {==}
def signed() -> Q.same(eval(P.root(),Q.neg(Q.natural(221n))),Q.neg(Q.natural(221n))): {==}
