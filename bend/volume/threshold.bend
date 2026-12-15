import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/rational.bend as Q
import ../math/log.bend as L
import ../math/floor.bend as G
import ../math/range.bend as R
import ./decay.bend as D
import ./cost.bend as K
import ./cost_proof.bend as C

# The logarithm takes the predecessor of its positive argument.
def index(p: B.Bits,e: B.Bits) -> Nat: L.floor_log2(L.quotient(p,e))

def power(+k: Nat) -> {R.pow(k) == C.two(k) : Nat}:
  match k:
    case 0n: {==}
    case 1n+j:
      %power(j) : {R.pow(1n+j) == Nat.double(_) : Nat}
      {==}

def step(+k: Nat,+x: Nat) -> {D.scale(1n+k,x) == Nat.double(D.scale(k,x)) : Nat}:
  match k:
    case 0n: P.twice(x)
    case 1n+j: step(j,Nat.add(x,x))

def scale(+k: Nat,+x: Nat) -> {Nat.mul(R.pow(k),x) == D.scale(k,x) : Nat}:
  match k:
    case 0n: P.zero(x)
    case 1n+j:
      %Equal.sym(Nat,D.scale(1n+j,x),Nat.double(D.scale(j,x)),step(j,x)) : {Nat.mul(R.pow(1n+j),x) == _ : Nat}
      %scale(j,x) : {Nat.mul(R.pow(1n+j),x) == Nat.double(_) : Nat}
      Equal.sym(Nat,Nat.double(Nat.mul(R.pow(j),x)),Nat.mul(R.pow(1n+j),x),P.shift(R.pow(j),x))

def left(+a: Nat,+x: Nat,b: Nat,h: G.Inside(a,x,b)) -> M.Le(a,x):
  (l,_) = h
  l

def right(a: Nat,+x: Nat,+b: Nat,h: G.Inside(a,x,b)) -> M.Le(1n+x,b):
  (_,r) = h
  r

def lower(+p: B.Bits,+e: B.Bits) ->
  {K.within(Q.Ratio{p,B.End{},e},B.encode(index(p,e))) == True{} : Bool}:
  +x: Q.Q = Q.Ratio{p,B.End{},e}
  +k = index(p,e)
  +d: Nat = 1n+B.value(e)
  +q = B.value(L.quotient(p,e))
  a = left(Nat.mul(q,d),B.value(p),Nat.mul(1n+q,d),G.divide(p,e))
  b = left(R.pow(k),1n+q,Nat.double(R.pow(k)),R.floor_log2(L.quotient(p,e)))
  %Equal.sym(Bool,K.within(x,B.encode(k)),C.ceiling(x,B.value(B.encode(k))),C.price(x,B.encode(k))) : {_ == True{} : Bool}
  %Equal.sym(Nat,B.value(B.encode(k)),k,P.encode(k)) : {C.ceiling(x,_) == True{} : Bool}
  %Equal.sym(Nat,Nat.add(Nat.mul(C.two(k),d),0n),Nat.mul(C.two(k),d),P.zero(Nat.mul(C.two(k),d))) : M.Le(_,Nat.add(B.value(p),d))
  %power(k) : M.Le(Nat.mul(_,d),Nat.add(B.value(p),d))
  %P.comm(d,B.value(p)) : M.Le(Nat.mul(R.pow(k),d),_)
  M.trans(Nat.mul(R.pow(k),d),Nat.mul(1n+q,d),Nat.add(d,B.value(p)),
    M.product(R.pow(k),1n+q,d,d,b,M.same(d)),
    M.sum(d,d,Nat.mul(q,d),B.value(p),M.same(d),a))

def upper(+p: B.Bits,+e: B.Bits) ->
  M.Le(1n+B.value(p),D.scale(1n+index(p,e),1n+B.value(e))):
  +k = index(p,e)
  +d: Nat = 1n+B.value(e)
  +q = B.value(L.quotient(p,e))
  a = right(Nat.mul(q,d),B.value(p),Nat.mul(1n+q,d),G.divide(p,e))
  b = right(R.pow(k),1n+q,Nat.double(R.pow(k)),R.floor_log2(L.quotient(p,e)))
  %scale(1n+k,d) : M.Le(1n+B.value(p),_)
  M.trans(1n+B.value(p),Nat.mul(1n+q,d),Nat.mul(R.pow(1n+k),d),a,
    M.product(1n+q,R.pow(1n+k),d,d,R.weaken(1n+q,R.pow(1n+k),b),M.same(d)))
