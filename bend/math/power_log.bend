import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./positive.bend as N
import ./floor.bend as G
import ./range.bend as R
import ./log.bend as L
import ./products.bend as A
import ./power_laws.bend as W

# Read the exponent of the actual m-th power. Store positive integers
# by predecessor so the range test never receives zero.
def sample(x: Nat,m: Nat) -> Nat:
  L.floor_log2(N.power(B.encode(Nat.sub(x,1n)),m))

def Inside(+x: Nat,+m: Nat,+e: Nat) -> Type:
  G.Inside(R.pow(e),N.repeat(x,m),R.pow(1n+e))

def bracket(+x: Nat,+m: Nat,h: M.Le(1n,x)) -> Inside(x,m,sample(x,m)):
  +d = B.encode(Nat.sub(x,1n))
  +b = N.power(d,m)
  +e = L.floor_log2(b)
  %G.restore(x,h) : G.Inside(R.pow(e),N.repeat(_,m),R.pow(1n+e))
  %P.encode(Nat.sub(x,1n)) : G.Inside(R.pow(e),N.repeat(1n+_,m),R.pow(1n+e))
  %N.power_ok(d,m) : G.Inside(R.pow(e),_,R.pow(1n+e))
  R.floor_log2(b)

# Closed intervals allow a product of zero factors to have exact size 1.
def Box(+x: Nat,m: Nat,l: Nat,u: Nat) -> Type:
  (M.Le(R.pow(l),N.repeat(x,m)) & M.Le(N.repeat(x,m),R.pow(u)))

def close(+x: Nat,+m: Nat,+e: Nat,b: Inside(x,m,e)) -> Box(x,m,e,1n+e):
  (lower,upper) = b
  (lower,R.weaken(N.repeat(x,m),R.pow(1n+e),upper))

def measured(+x: Nat,+m: Nat,h: M.Le(1n,x)) ->
  Box(x,m,sample(x,m),1n+sample(x,m)):
  close(x,m,sample(x,m),bracket(x,m,h))

def identity(+m: Nat) -> {N.repeat(1n,m) == 1n : Nat}:
  match m:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Nat,N.repeat(1n,k),1n,identity(k)) : {Nat.mul(1n,_) == 1n : Nat}
      {==}

def EqualOne(+x: Nat) -> Type: (M.Le(1n,x) & M.Le(x,1n))

def empty(+m: Nat) -> Box(1n,m,0n,0n):
  %Equal.sym(Nat,N.repeat(1n,m),1n,identity(m)) : EqualOne(_)
  ({==},{==})

def unscale(+a: Nat,+b: Nat,h: M.Le(Nat.double(a),Nat.double(b))) -> M.Le(a,b):
  match a b:
    case 0n _: M.zero(b)
    case 1n+k 0n: M.impossible(M.Le(1n+k,0n),h)
    case 1n+k 1n+j: unscale(k,j,h)

def compare(+i: Nat,+j: Nat,h: M.Le(R.pow(i),R.pow(j))) -> M.Le(i,j):
  match i j:
    case 0n _: M.zero(j)
    case 1n+k 1n+t: compare(k,t,unscale(R.pow(k),R.pow(t),h))
    case 1n+k 0n:
      M.impossible(M.Le(1n+k,0n),M.trans(2n,R.pow(1n+k),1n,R.twice(1n,R.pow(k),G.nonzero(k)),h))

def Span(l: Nat,+x: Nat,u: Nat) -> Type: (M.Le(R.pow(l),x) & M.Le(x,R.pow(u)))

def combine(+x: Nat,+y: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,
            h: Span(a,x,b),j: Span(c,y,d)) ->
  Span(Nat.add(a,c),Nat.mul(x,y),Nat.add(b,d)):
  (xl,xu) = h
  (yl,yu) = j
  (%Equal.sym(Nat,R.pow(Nat.add(a,c)),Nat.mul(R.pow(a),R.pow(c)),W.dyadic(a,c)) :
      M.Le(_,Nat.mul(x,y))
   M.product(R.pow(a),x,R.pow(c),y,xl,yl),
   %Equal.sym(Nat,R.pow(Nat.add(b,d)),Nat.mul(R.pow(b),R.pow(d)),W.dyadic(b,d)) :
      M.Le(Nat.mul(x,y),_)
   M.product(x,R.pow(b),y,R.pow(d),xu,yu))

def join(+x: Nat,+y: Nat,+m: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,
         h: Box(x,m,a,b),j: Box(y,m,c,d)) ->
  Box(Nat.mul(x,y),m,Nat.add(a,c),Nat.add(b,d)):
  %Equal.sym(Nat,N.repeat(Nat.mul(x,y),m),Nat.mul(N.repeat(x,m),N.repeat(y,m)),
             W.product(x,y,m)) : Span(Nat.add(a,c),_,Nat.add(b,d))
  combine(N.repeat(x,m),N.repeat(y,m),a,b,c,d,h,j)

def Within(+l: Nat,+x: Nat,u: Nat) -> Type: (M.Le(l,x) & M.Le(x,u))

def locate(+x: Nat,+m: Nat,+e: Nat,+l: Nat,+u: Nat,j: Inside(x,m,e),h: Box(x,m,l,u)) ->
  Within(l,e,u):
  (a,b) = j
  (low,high) = h
  (W.reflect(l,1n+e,M.trans(1n+R.pow(l),1n+N.repeat(x,m),R.pow(1n+e),low,b)),
   compare(e,u,M.trans(R.pow(e),N.repeat(x,m),R.pow(u),a,high)))

def read(+x: Nat,+m: Nat,+l: Nat,+u: Nat,pos: M.Le(1n,x),h: Box(x,m,l,u)) ->
  Within(l,sample(x,m),u):
  locate(x,m,sample(x,m),l,u,bracket(x,m,pos),h)

def copies(+x: Nat,+m: Nat,+n: Nat,pos: M.Le(1n,x)) ->
  Box(N.repeat(x,n),m,Nat.mul(n,sample(x,m)),Nat.mul(n,1n+sample(x,m))):
  match n:
    case 0n: empty(m)
    case 1n+k:
      +e = sample(x,m)
      M.twice(Nat.is_le(1n,x),pos,Box(N.repeat(x,1n+k),m,Nat.mul(1n+k,e),Nat.mul(1n+k,1n+e)),
        a => b => join(x,N.repeat(x,k),m,e,1n+e,Nat.mul(k,e),Nat.mul(k,1n+e),
          measured(x,m,a),copies(x,m,k,b)))

def raise(+x: Nat,+m: Nat,+n: Nat,h: M.Le(1n,x)) ->
  Box(x,Nat.mul(m,n),Nat.mul(n,sample(x,m)),Nat.mul(n,1n+sample(x,m))):
  +e = sample(x,m)
  %W.iterate(x,n,m) : Span(Nat.mul(n,e),_,Nat.mul(n,1n+e))
  copies(x,m,n,h)

def overlap(+x: Nat,+m: Nat,+l: Nat,+u: Nat,+a: Nat,+b: Nat,
            h: Box(x,m,l,u),j: Box(x,m,a,b)) -> M.Le(l,b):
  (lo,_) = h
  (_,hi) = j
  compare(l,b,M.trans(R.pow(l),N.repeat(x,m),R.pow(b),lo,hi))

# Samples at arbitrary positive denominators m,n give overlapping
# intervals of widths 1/m and 1/n. Neither divides the other in general.
def cross(+x: Nat,+m: Nat,+n: Nat,h: M.Le(1n,x)) ->
  M.Le(Nat.mul(n,sample(x,m)),Nat.mul(m,1n+sample(x,n))):
  +e = sample(x,m)
  +f = sample(x,n)
  M.twice(Nat.is_le(1n,x),h,M.Le(Nat.mul(n,e),Nat.mul(m,1n+f)),a => b =>
    overlap(x,Nat.mul(m,n),Nat.mul(n,e),Nat.mul(n,1n+e),Nat.mul(m,f),Nat.mul(m,1n+f),
      raise(x,m,n,a),
      %A.flip(n,m) : Box(x,_,Nat.mul(m,f),Nat.mul(m,1n+f))
      raise(x,n,m,b)))

def fixed() -> {sample(2n,5n) == 5n : Nat}: {==}
def fractional() -> {sample(3n,7n) == 11n : Nat}: {==}
def nonnested() -> M.Le(33n,35n): cross(3n,7n,3n,{==})
