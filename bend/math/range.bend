import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ../adder/peak.bend as A
import ../primes/division.bend as D
import ../primes/euclid.bend as E
import ./dyadic.bend as Y
import ./log.bend as L
import ./reduce.bend as R
import ./floor.bend as G
import ./isqrt.bend as I

# The same bit length controls log reduction, the dyadic allowance
# and the sampling plan. High zero digits may be present on input.
def pow(p: Nat) -> Nat: B.value(Y.scale(p))
def lower(x: B.Bits) -> Nat:
  match x:
    case B.End{}: 0n
    case B.Digit{_,t}: pow(R.width(t))

def Bounds(+x: B.Bits) -> Type: G.Inside(lower(x),B.value(x),pow(R.width(x)))

def twice(+x: Nat,+y: Nat,h: M.Le(x,y)) -> M.Le(Nat.double(x),Nat.double(y)):
  match x y:
    case 0n _: M.zero(Nat.double(y))
    case 1n+k 0n: M.impossible(M.Le(Nat.double(1n+k),0n),h)
    case 1n+k 1n+j: twice(k,j,h)

def left(+a: Bool,+x: Nat,+y: Nat,h: M.Le(x,y)) ->
  M.Le(Nat.double(x),B.put(a,Nat.double(y))):
  match a:
    case False{}: twice(x,y,h)
    case True{}: M.more(Nat.double(x),Nat.double(y),twice(x,y,h))

def right(+a: Bool,+x: Nat,+y: Nat,h: M.Le(1n+x,y)) ->
  M.Le(1n+B.put(a,Nat.double(x)),Nat.double(y)):
  match y:
    case 0n: M.impossible(M.Le(1n+B.put(a,Nat.double(x)),0n),h)
    case 1n+k: I.digit_bound(a,x,k,h)

def digit(+b: Bool,+x: B.Bits,h: Bounds(x)) -> Bounds(D.trim_head(b,x)):
  match b x:
    case False{} B.End{}: ({==},{==})
    case True{} B.End{}: ({==},{==})
    case _ B.Digit{a,+t}:
      (l,r) = h
      +v = B.value(B.Digit{a,t})
      (left(b,pow(R.width(t)),v,l),right(b,v,Nat.double(pow(R.width(t))),r))

def bounds(+x: B.Bits) -> Bounds(D.trim(x)):
  match x:
    case B.End{}: ({==},{==})
    case B.Digit{a,t}: digit(a,D.trim(t),bounds(t))

def Range(p: Nat,+e: Nat) -> Type: G.Inside(pow(e),1n+p,Nat.double(pow(e)))

def read(+x: B.Bits,+p: Nat,h: Bounds(x),j: {B.value(x) == 1n+p : Nat}) ->
  Range(p,R.width(O.tail(x))):
  match x:
    case B.End{}:
      M.impossible(Range(p,0n),Equal.cong(Nat,Bool,O.positive,0n,1n+p,j))
    case B.Digit{b,+t}:
      +v = pow(R.width(t))
      %j : G.Inside(v,_,Nat.double(v))
      h

def floor_log2(+pred: B.Bits) -> Range(B.value(pred),L.floor_log2(pred)):
  +x = L.next(pred)
  read(D.trim(x),B.value(pred),bounds(x),
    %P.bump(pred,True{}) : {B.value(D.trim(x)) == _ : Nat}
    E.trim(x))

# If s <= n < 2s, the reduced ratio (n-s)/(n+s) is at most 1/3.
def triple(+x: Nat) -> Nat: Nat.add(x,Nat.add(x,x))

def weaken(+x: Nat,+y: Nat,h: M.Le(1n+x,y)) -> M.Le(x,y):
  match y:
    case 0n: M.impossible(M.Le(x,0n),h)
    case 1n+k: M.more(x,k,h)

def part(+n: Nat,+s: Nat,h: M.Le(s,n),j: M.Le(1n+n,Nat.double(s))) ->
  M.Le(Nat.sub(n,s),s):
  +k = Nat.sub(n,s)
  I.cancel(s,k,s,
    %Equal.sym(Nat,Nat.add(s,k),n,A.restore(s,n,h)) : M.Le(_,Nat.add(s,s))
    %Equal.sym(Nat,Nat.add(s,s),Nat.double(s),P.twice(s)) : M.Le(n,_)
    weaken(n,Nat.double(s),j))

def reduced(+n: Nat,+s: Nat,h: M.Le(s,n),j: M.Le(1n+n,Nat.double(s))) ->
  M.Le(triple(Nat.sub(n,s)),Nat.add(n,s)):
  +k = Nat.sub(n,s)
  M.twice(Nat.is_le(s,n),h,M.Le(triple(k),Nat.add(n,s)),a => b =>
    %A.restore(s,n,a) : M.Le(triple(k),Nat.add(_,s))
    %P.comm(k,s) : M.Le(triple(k),Nat.add(_,s))
    %Equal.sym(Nat,Nat.add(Nat.add(k,s),s),Nat.add(k,Nat.add(s,s)),P.assoc(k,s,s)) :
      M.Le(triple(k),_)
    %Equal.sym(Nat,Nat.add(k,k),Nat.double(k),P.twice(k)) : M.Le(Nat.add(k,_),Nat.add(k,Nat.add(s,s)))
    %Equal.sym(Nat,Nat.add(s,s),Nat.double(s),P.twice(s)) : M.Le(Nat.add(k,Nat.double(k)),Nat.add(k,_))
    M.sum(k,k,Nat.double(k),Nat.double(s),M.same(k),twice(k,s,part(n,s,b,j))))
