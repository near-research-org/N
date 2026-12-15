import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./log.bend as L
import ./dyadic.bend as Y
import ./positive.bend as N
import ./power_laws.bend as W
import ./range.bend as R
import ./power_log.bend as E
import ./product_log.bend as G
import ./rational.bend as Q
import ./floor.bend as F

# The runtime accepts arbitrary-length predecessor words. Only the
# length of the powered word and the precision become unary naturals.
def exponent(p: Nat,x: B.Bits) -> Nat: L.floor_log2(N.power(x,1n+p))
def signal(+p: Nat,x: B.Bits) -> B.Bits: B.mul(L.log_two(p),B.encode(exponent(p,x)))
def scale(+p: Nat) -> B.Bits: Y.shift(p,B.encode(1n+p))
def read(+p: Nat,x: B.Bits) -> Q.Q: Q.Ratio{signal(p,x),B.End{},L.prev(scale(p))}
def ratio(+p: Nat,x: B.Bits,y: B.Bits) -> Q.Q: Q.Ratio{signal(p,x),signal(p,y),L.prev(scale(p))}

def both(+a: Nat,+b: Nat,h: M.Le(a,b),j: M.Le(b,a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+k: M.impossible({0n == 1n+k : Nat},j)
    case 1n+k 0n: M.impossible({1n+k == 0n : Nat},h)
    case 1n+k 1n+t:
      %both(k,t,h,j) : {1n+k == 1n+_ : Nat}
      {==}

def unique(+x: Nat,+m: Nat,+e: Nat,+f: Nat,a: E.Inside(x,m,e),b: E.Inside(x,m,f)) ->
  {e == f : Nat}:
  (el,eh) = a
  (fl,fh) = b
  +v = N.repeat(x,m)
  both(e,f,
    W.reflect(e,1n+f,M.trans(1n+R.pow(e),1n+v,R.pow(1n+f),el,fh)),
    W.reflect(f,1n+e,M.trans(1n+R.pow(f),1n+v,R.pow(1n+e),fl,eh)))

def exact(+p: Nat,+x: B.Bits) -> {exponent(p,x) == E.sample(N.value(x),1n+p) : Nat}:
  +m = Nat.add(1n,p)
  +e = exponent(p,x)
  +v = N.value(x)
  unique(v,m,e,E.sample(v,m),
    %N.power_ok(x,m) : F.Inside(R.pow(e),_,R.pow(1n+e))
    R.floor_log2(N.power(x,m)),
    E.bracket(v,m,M.zero(B.value(x))))

def measured(+p: Nat,+x: B.Bits) -> {B.value(signal(p,x)) == G.reading(p,N.value(x)) : Nat}:
  +y = B.value(signal(p,x))
  %exact(p,x) : {y == Nat.mul(G.unit(p),_) : Nat}
  %P.encode(exponent(p,x)) : {y == Nat.mul(G.unit(p),_) : Nat}
  P.mul(L.log_two(p),B.encode(exponent(p,x)))

def scaled(+p: Nat) -> {B.value(scale(p)) == G.denominator(p) : Nat}:
  %P.encode(1n+p) : {B.value(scale(p)) == Nat.mul(R.pow(p),_) : Nat}
  F.shift(p,B.encode(1n+p))

def valid(+p: Nat) -> M.Le(1n,G.denominator(p)):
  M.product(1n,R.pow(p),1n,1n+p,W.positive(p),M.zero(p))

def denominator(+p: Nat) -> {N.value(L.prev(scale(p))) == G.denominator(p) : Nat}:
  %scaled(p) : {N.value(L.prev(scale(p))) == _ : Nat}
  F.previous(scale(p),%Equal.sym(Nat,B.value(scale(p)),G.denominator(p),scaled(p)) : M.Le(1n,_)
    valid(p))
