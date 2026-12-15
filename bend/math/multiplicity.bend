import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../primes/division.bend as D
import ../primes/euclid.bend as E
import ./range.bend as G
import ./reduce.bend as R
import ./local.bend as L
import ./products.bend as A

# The final division has a nonzero remainder strictly below p.
# Each preceding division is exact. The modulus is p=2+r.
def Factors(+x: Nat,+r: Nat,k: Nat) -> Type:
  match k:
    case 0n:
      &q:Nat -> &a:Nat -> (M.Le(a,r) & {Nat.add(1n+a,Nat.mul(q,2n+r)) == x : Nat})
    case 1n+j:
      &y:Nat -> ({Nat.mul(y,2n+r) == x : Nat} & Factors(y,r,j))

def half(+x: Nat,+y: Nat,h: M.Le(1n+Nat.double(x),Nat.double(y))) -> M.Le(1n+x,y):
  match x y:
    case 0n 0n: h
    case 0n 1n+j: M.zero(j)
    case 1n+k 0n: M.impossible(M.Le(2n+k,0n),h)
    case 1n+k 1n+j: half(k,j,h)

def positive(+x: Nat,+r: Nat,h: M.Le(1n,Nat.mul(x,2n+r))) -> M.Le(1n,x):
  match x:
    case 0n: h
    case 1n+k: M.zero(k)

def twice(+x: Nat) -> {Nat.mul(x,2n) == Nat.double(x) : Nat}:
  %A.flip(2n,x) : {_ == Nat.double(x) : Nat}
  %Equal.sym(Nat,Nat.add(x,0n),x,P.zero(x)) : {Nat.add(x,_) == Nat.double(x) : Nat}
  P.twice(x)

def shrink(+x: Nat,+r: Nat,+y: Nat,h: M.Le(1n+Nat.mul(x,2n+r),Nat.double(y))) ->
  M.Le(1n+x,y):
  half(x,y,M.trans(1n+Nat.double(x),1n+Nat.mul(x,2n+r),Nat.double(y),
    %twice(x) : M.Le(_,Nat.mul(x,2n+r))
    A.left(x,2n,2n+r,M.zero(r)),h))

def Spec(+k: Nat,+x: Nat,r: Nat,q: Nat) -> Type:
  M.Le(1n,x) -> M.Le(1n+x,G.pow(k)) -> Factors(x,r,q)

def remainder(+x: B.Bits,+r: Nat) ->
  M.Le(B.value(D.residue(x,B.encode(1n+r))),1n+r):
  %P.encode(1n+r) : M.Le(B.value(D.residue(x,B.encode(1n+r))),_)
  E.remainder_bound(x,B.encode(1n+r))

def walk(+k: Nat,+rest: Nat,+q: B.Bits,+r: Nat,small: M.Le(rest,1n+r)) ->
  Spec(k,Nat.add(rest,Nat.mul(B.value(q),2n+r)),r,L.count(k,rest,q,B.encode(1n+r))):
  match k rest:
    case 0n _:
      +x = Nat.add(rest,Nat.mul(B.value(q),2n+r))
      lo => hi => M.impossible(Factors(x,r,0n),M.trans(1n,x,0n,lo,hi))
    case 1n+j 1n+a:
      lo => hi => (B.value(q),a,(small,{==}))
    case 1n+j 0n:
      +qr = D.divide(q,B.encode(1n+r))
      +s = B.value(D.remainder(qr))
      +v = D.quotient(qr)
      +p = L.count(j,s,v,B.encode(1n+r))
      go: Spec(j,B.value(q),r,p) =
        %L.reconstruction(q,r) : Spec(j,_,r,p)
        walk(j,s,v,r,remainder(q,r))
      lo => hi => (B.value(q),{==},go(positive(B.value(q),r,lo),shrink(B.value(q),r,G.pow(j),hi)))

def upper(+x: Nat,+lo: Nat,+hi: Nat,bounds: (M.Le(lo,x) & M.Le(1n+x,hi))) ->
  M.Le(1n+x,hi):
  (_,h) = bounds
  h

def width(+x: B.Bits) ->
  M.Le(1n+B.value(x),G.pow(R.width(D.trim(x)))):
  %E.trim(x) : M.Le(1n+_,G.pow(R.width(D.trim(x))))
  upper(B.value(D.trim(x)),G.lower(D.trim(x)),G.pow(R.width(D.trim(x))),G.bounds(x))

def exact(+x: B.Bits,+r: Nat,pos: M.Le(1n,B.value(x))) ->
  Factors(B.value(x),r,L.order(x,r)):
  +qr = D.divide(x,B.encode(1n+r))
  +k = R.width(D.trim(x))
  go: Spec(k,B.value(x),r,L.order(x,r)) =
    %L.reconstruction(x,r) : Spec(k,_,r,L.order(x,r))
    walk(k,B.value(D.remainder(qr)),D.quotient(qr),r,remainder(x,r))
  go(pos,width(x))
