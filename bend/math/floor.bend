import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../adder/order.bend as O
import ../primes/euclid.bend as E
import ../primes/division.bend as D
import ./isqrt.bend as I
import ./dyadic.bend as Y
import ./log.bend as L

# Express rounding down by two integer inequalities, including ties.
def Inside(a: Nat,+x: Nat,b: Nat) -> Type: (M.Le(a,x) & M.Le(1n+x,b))
def Root(+r: Nat,x: Nat) -> Type: Inside(I.sq(r),x,I.sq(1n+r))

def decompose(+r: Nat,+m: Nat,h: M.Le(m,Nat.double(r))) ->
  Root(r,Nat.add(m,I.sq(r))):
  +s = I.sq(r)
  %Equal.sym(Nat,I.sq(1n+r),1n+Nat.add(Nat.double(r),s),I.succ_sq(r)) :
    Inside(s,Nat.add(m,s),_)
  (M.widen(s,s,m,M.same(s)),M.sum(m,Nat.double(r),s,s,h,M.same(s)))

def root(+x: B.Bits) -> Root(B.value(D.trim(I.root(x))),B.value(x)):
  +r = B.value(I.root(x))
  %Equal.sym(Nat,B.value(D.trim(I.root(x))),r,E.trim(I.root(x))) : Root(_,B.value(x))
  %I.exact(x) : Root(r,_)
  decompose(r,B.value(I.rem(I.solve(x))),I.remainder_bound(x))

def Quotient(+q: Nat,+d: Nat,x: Nat) -> Type:
  Inside(Nat.mul(q,d),x,Nat.mul(1n+q,d))

def divide(+x: B.Bits,+p: B.Bits) ->
  Quotient(B.value(L.quotient(x,p)),1n+B.value(p),B.value(x)):
  +q = B.value(L.quotient(x,p))
  +d: Nat = 1n+B.value(p)
  +r = B.value(D.residue(x,p))
  +cost = Nat.mul(q,d)
  %E.exact(x,p) : Quotient(q,d,_)
  (M.widen(cost,cost,r,M.same(cost)),
   M.sum(1n+r,d,cost,cost,E.remainder_bound(x,p),M.same(cost)))

def shift(+p: Nat,+x: B.Bits) ->
  {B.value(Y.shift(p,x)) == Nat.mul(B.value(Y.scale(p)),B.value(x)) : Nat}:
  match p:
    case 0n: Equal.sym(Nat,Nat.add(B.value(x),0n),B.value(x),P.zero(B.value(x)))
    case 1n+k:
      %P.shift(B.value(Y.scale(k)),B.value(x)) : {B.value(Y.shift(1n+k,x)) == _ : Nat}
      Equal.cong(Nat,Nat,t => Nat.double(t),B.value(Y.shift(k,x)),
        Nat.mul(B.value(Y.scale(k)),B.value(x)),shift(k,x))

def nonzero(+p: Nat) -> M.Le(1n,B.value(Y.scale(p))):
  match p:
    case 0n: {==}
    case 1n+k:
      +u = B.value(Y.scale(k))
      %P.twice(u) : M.Le(1n,_)
      M.widen(1n,u,u,nonzero(k))

def restore(+x: Nat,h: M.Le(1n,x)) -> {1n+Nat.sub(x,1n) == x : Nat}:
  match x:
    case 0n: M.impossible({1n == 0n : Nat},h)
    case 1n+k: Equal.cong(Nat,Nat,t => 1n+t,Nat.sub(k,0n),k,E.sub_zero(k))

def previous(+s: B.Bits,h: M.Le(1n,B.value(s))) ->
  {1n+B.value(L.prev(s)) == B.value(s) : Nat}:
  +v: Nat = 1n+B.value(L.prev(s))
  %restore(B.value(s),h) : {v == _ : Nat}
  %O.sub_ok(s,Y.one()) : {v == 1n+_ : Nat}
  Equal.cong(Nat,Nat,t => 1n+t,B.value(L.prev(s)),B.value(O.sub(s,Y.one())),E.trim(O.sub(s,Y.one())))

def scale(+p: Nat) -> {1n+B.value(L.prev(Y.scale(p))) == B.value(Y.scale(p)) : Nat}:
  previous(Y.scale(p),nonzero(p))
