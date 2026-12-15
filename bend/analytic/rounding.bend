import Base
import ../primes/sums.bend as S
import ../primes/division.bend as D
import ../math/isqrt.bend as I
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/rational.bend as Q
import ../math/dyadic.bend as Y
import ../math/positive.bend as N
import ../math/log.bend as L
import ../math/floor.bend as G
import ../primes/record.bend as R
import ./transform.bend as F

# Every input row survives, keeping its logarithm. The inequalities
# concern ordinary natural values, independently of bit padding.
def divisor(+a: Nat,u: Nat,n: Nat) -> Nat: Nat.mul(1n+u,N.repeat(1n+n,a))

def first_den(+a: Nat,+u: B.Bits,+n: B.Bits) ->
  {N.value(F.first_den(a,u,n)) == divisor(a,B.value(u),B.value(n)) : Nat}:
  %N.power_ok(n,a) : {N.value(F.first_den(a,u,n)) == Nat.mul(N.value(u),_) : Nat}
  N.both(u,N.power(n,a))

def Initial(+a: Nat,+u: Nat,xs: List<&2,R.Reading>,ys: List<&2,F.Moment>) -> Type:
  match xs ys:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case R.Gap{n,l,x} <> tail F.Cell{r,q} <> rest:
      ({l == r : B.Bits} & (G.Quotient(B.value(q),divisor(a,u,B.value(n)),B.value(x)) &
        Initial(a,u,tail,rest)))
    case _ _: {False{} == True{} : Bool}

def initial(+a: Nat,+u: B.Bits,+xs: List<&2,R.Reading>) ->
  Initial(a,B.value(u),xs,F.initial(xs,a,u)):
  match xs:
    case Nil{}: {==}
    case R.Gap{+n,l,+x} <> tail:
      +d = F.first_den(a,u,n)
      ({==},(%first_den(a,u,n) : G.Quotient(B.value(L.quotient(x,d)),_,B.value(x))
               G.divide(x,d),initial(a,u,tail)))

def unit(p: Nat) -> Nat: B.value(Y.scale(p))
def factor(p: Nat,j: Nat,u: Nat) -> Nat: Nat.mul(unit(p),Nat.mul(1n+u,1n+j))

def next_den(+p: Nat,+j: Nat,+u: B.Bits) ->
  {N.value(F.next_den(p,j,u)) == factor(p,j,B.value(u)) : Nat}:
  +v = N.value(F.next_den(p,j,u))
  %P.encode(j) : {v == Nat.mul(unit(p),Nat.mul(N.value(u),1n+_)) : Nat}
  %N.both(u,B.encode(j)) : {v == Nat.mul(unit(p),_) : Nat}
  %G.scale(p) : {v == Nat.mul(_,N.value(Q.both(u,B.encode(j)))) : Nat}
  N.both(L.prev(Y.scale(p)),Q.both(u,B.encode(j)))

def lift(w: Nat,l: Nat,u: Nat) -> Nat: Nat.mul(Nat.mul(w,l),u)

def numerator(+w: B.Bits,+l: B.Bits,+u: B.Bits) ->
  {B.value(B.mul(B.mul(w,l),u)) == lift(B.value(w),B.value(l),B.value(u)) : Nat}:
  %P.mul(w,l) : {B.value(B.mul(B.mul(w,l),u)) == Nat.mul(_,B.value(u)) : Nat}
  P.mul(B.mul(w,l),u)

def Step(+d: Nat,+u: Nat,xs: List<&2,F.Moment>,ys: List<&2,F.Moment>) -> Type:
  match xs ys:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case F.Cell{+l,x} <> tail F.Cell{r,q} <> rest:
      ({l == r : B.Bits} & (G.Quotient(B.value(q),d,lift(B.value(x),B.value(l),u)) &
        Step(d,u,tail,rest)))
    case _ _: {False{} == True{} : Bool}

def propagate(+d: B.Bits,+u: B.Bits,+xs: List<&2,F.Moment>) ->
  Step(N.value(d),B.value(u),xs,F.propagate(xs,u,d)):
  match xs:
    case Nil{}: {==}
    case F.Cell{+l,+x} <> tail:
      +w = B.mul(B.mul(x,l),u)
      ({==},(%numerator(x,l,u) : G.Quotient(B.value(L.quotient(w,d)),N.value(d),_)
               G.divide(w,d),propagate(d,u,tail)))

def tick(+p: Nat,+j: Nat,+u: B.Bits,+xs: List<&2,F.Moment>) ->
  Step(factor(p,j,B.value(u)),B.value(u),xs,F.tick(p,j,u,xs)):
  %next_den(p,j,u) : Step(_,B.value(u),xs,F.tick(p,j,u,xs))
  propagate(F.next_den(p,j,u),u,xs)

def sum(xs: List<&2,F.Moment>) -> Nat:
  match xs:
    case Nil{}: 0n
    case F.Cell{_,x} <> tail: Nat.add(B.value(x),sum(tail))

def total(+xs: List<&2,F.Moment>) -> {B.value(F.total(xs)) == sum(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case F.Cell{l,+w} <> +tail:
      %total(tail) : {B.value(F.total(F.Cell{l,w} <> tail)) == Nat.add(B.value(w),_) : Nat}
      P.add(w,F.total(tail))

def Amplitude(+s: Nat,w: Nat,a: Q.Q) -> Type:
  match a:
    case Q.Ratio{x,y,d}:
      ({y == B.End{} : B.Bits} & ({N.value(d) == s : Nat} & G.Root(B.value(x),Nat.mul(s,w))))

def rounded(+p: Nat,+xs: List<&2,F.Moment>) ->
  Amplitude(unit(p),sum(xs),F.amplitude(p,F.total(xs))):
  +w = F.total(xs)
  %total(xs) : Amplitude(unit(p),_,F.amplitude(p,w))
  ({==},(G.scale(p),%G.shift(p,w) : G.Root(B.value(D.trim(I.root(Y.shift(p,w)))),_)
                       G.root(Y.shift(p,w))))

# One common list of rows supplies all coefficients. A witness for
# each transition must satisfy the two floor inequalities for every row.
def Series(n: Nat,+p: Nat,+j: Nat,+u: Nat,+xs: List<&2,F.Moment>,a: List<&2,Q.Q>) -> Type:
  match n a:
    case 0n Nil{}: {0n == 0n : Nat}
    case 1n+k y <> tail:
      (Amplitude(unit(p),sum(xs),y) & &next:List<&2,F.Moment> ->
        (Step(factor(p,j,u),u,xs,next) & Series(k,p,1n+j,u,next,tail)))
    case _ _: {False{} == True{} : Bool}

def series(+n: Nat,+p: Nat,+j: Nat,+u: B.Bits,+xs: List<&2,F.Moment>) ->
  Series(n,p,j,B.value(u),xs,F.series(n,p,j,u,xs)):
  match n:
    case 0n: {==}
    case 1n+k:
      +ys = F.tick(p,j,u,xs)
      (rounded(p,xs),(ys,(tick(p,j,u,xs),series(k,p,1n+j,u,ys))))

# Connect the specification to the amplitudes actually used by read.
def Sample(problem: F.Problem,sample: F.Sampling,a: List<&2,Q.Q>) -> Type:
  match problem sample:
    case F.Level{d,k,c} F.Window{pred,count,+p,n,+u}:
      gaps = R.reference(R.rows(count,S.config(p,d),1n+k,pred))
      (&xs:List<&2,F.Moment> ->
        (Initial(2n+c,B.value(u),gaps,xs) & Series(n,p,0n,B.value(u),xs,a)))

def amplitudes(+problem: F.Problem,+sample: F.Sampling) ->
  Sample(problem,sample,F.amplitudes(problem,sample)):
  match problem sample:
    case F.Level{d,k,+c} F.Window{pred,count,+p,+n,+u}:
      +gaps = R.reference(R.rows(count,S.config(p,d),1n+k,pred))
      +xs = F.initial(gaps,2n+c,u)
      (xs,(initial(2n+c,u,gaps),series(n,p,0n,u,xs)))
