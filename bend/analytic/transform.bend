import Base
import ../adder/binary.bend as B
import ../math/rational.bend as Q
import ../math/positive.bend as Pos
import ../math/complex.bend as Z
import ../math/log.bend as L
import ../math/dyadic.bend as Y
import ../math/isqrt.bend as I
import ../math/tails.bend as T
import ../primes/division.bend as D
import ../primes/record.bend as P
import ../primes/sums.bend as S
import ./rays.bend as R

# Start at an integer a >= 2. The multiplier t is u/(u+1).
# After j transfers a row approximates
# (1-t) * gap(n) * n^(-a) * (t log n)^j / j!.
type Moment is Data:
  Cell{log: B.Bits,weight: B.Bits}

# Keep every divisor positive by construction, encoded by its predecessor.
def first_den(a: Nat,u: B.Bits,pred: B.Bits) -> B.Bits:
  Q.both(u,Pos.power(pred,a))

def initial(xs: List<&2,P.Reading>,+a: Nat,+u: B.Bits) -> List<&2,Moment>:
  match xs:
    case Nil{}: []
    case P.Gap{pred,l,w} <> tail:
      Cell{l,L.quotient(w,first_den(a,u,pred))} <> initial(tail,a,u)

def total(xs: List<&2,Moment>) -> B.Bits:
  match xs:
    case Nil{}: B.End{}
    case Cell{_,w} <> tail: B.add(w,total(tail))

def propagate(xs: List<&2,Moment>,+u: B.Bits,+pred: B.Bits) -> List<&2,Moment>:
  match xs:
    case Nil{}: []
    case Cell{+l,w} <> tail:
      v = L.quotient(B.mul(B.mul(w,l),u),pred)
      Cell{l,v} <> propagate(tail,u,pred)

def next_den(p: Nat,j: Nat,u: B.Bits) -> B.Bits:
  Q.both(L.prev(Y.scale(p)),Q.both(u,B.encode(j)))

def tick(p: Nat,j: Nat,+u: B.Bits,xs: List<&2,Moment>) -> List<&2,Moment>:
  propagate(xs,u,next_den(p,j,u))

# The square root allows both squared spin readings to share each
# nonnegative weight. Keep the denominator fixed through all orders.
def amplitude(+p: Nat,w: B.Bits) -> Q.Q:
  Q.Ratio{D.trim(I.root(Y.shift(p,w))),B.End{},L.prev(Y.scale(p))}

def series(n: Nat,+p: Nat,+j: Nat,+u: B.Bits,+xs: List<&2,Moment>) -> List<&2,Q.Q>:
  match n:
    case 0n: []
    case 1n+k: amplitude(p,total(xs)) <> series(k,p,1n+j,u,tick(p,j,u,xs))

# k=2+extra, a=2+center. No anchor or Taylor coefficient is an input.
type Problem is Data:
  Level{twist: B.Bits,extra: Nat,center: Nat}

type Sampling is Data:
  Window{pred: B.Bits,count: Nat,places: Nat,terms: Nat,u: B.Bits}

def moments(problem: Problem,sample: Sampling) -> List<&2,Moment>:
  match problem sample:
    case Level{d,k,a} Window{pred,count,bits,_,u}:
      rows = P.rows(count,S.config(bits,d),1n+k,pred)
      initial(P.reference(rows),1n+1n+a,u)

def amplitudes(problem: Problem,+sample: Sampling) -> List<&2,Q.Q>:
  match sample:
    case Window{pred,count,+p,+n,+u}:
      series(n,p,0n,u,moments(problem,Window{pred,count,p,n,u}))

def wave(problem: Problem,sample: Sampling,h: Z.C,z: Z.C) -> R.Wave:
  R.Series{h,z,amplitudes(problem,sample)}

# i+1 integers, starting at u+1. With v=floor(log2(i+1)), let
# u=1+floor(v^(1/4)). Thus u^2 is little-o of the log of the cutoff.
def plan(+i: Nat) -> Sampling:
  +v = L.floor_log2(B.encode(i))
  +u = L.next(D.trim(I.root(I.root(B.encode(v)))))
  +q = B.value(u)
  Window{u,1n+i,Nat.mul(1n+v,1n+v),1n+Nat.mul(q,q),u}

type Spin is Data:
  Direction{initial: Z.C,step: Z.C}

def read(problem: Problem,i: Nat,dir: Spin) -> R.Wave:
  match dir:
    case Direction{h,z}: wave(problem,plan(i),h,z)

def draw(problem: Problem,dirs: Nat -> Spin,+i: Nat) -> R.Wave:
  read(problem,i,dirs(i))

def exclude(+problem: Problem,dirs: Nat -> Spin,
            low: T.Nonpositive(i => R.radial(read(problem,i,dirs(i)))),
            high: T.Positive(i => R.projected(read(problem,i,dirs(i))))) -> T.Cannot():
  R.no_pole(i => draw(problem,dirs,i),low,high)
