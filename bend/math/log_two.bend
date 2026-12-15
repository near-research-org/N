import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ../volume/gains.bend as G
import ./log.bend as L
import ./log_proof.bend as H
import ./range.bend as R
import ./dyadic.bend as Y
import ./products.bend as A
import ./positive.bend as N
import ./multiplicity.bend as D

# At ratio 1/3 each Horner step takes floor(S/(2j+1)) and
# floor(rest/9). The invariant 2 rest <= 3 S gives 2 v <= S.
def tail(+s: Nat,+v: Nat,+r: Nat,small: M.Le(Nat.mul(v,9n),Nat.mul(1n,r)),
         rest: M.Le(Nat.mul(r,2n),Nat.mul(s,3n))) -> M.Le(Nat.mul(v,2n),s):
  G.factor(Nat.mul(v,2n),s,3n,{==},
    %Equal.sym(Nat,Nat.mul(Nat.mul(v,2n),3n),Nat.mul(v,6n),A.assoc(v,2n,3n)) :
      M.Le(_,Nat.mul(s,3n))
    M.trans(Nat.mul(v,6n),Nat.mul(v,9n),Nat.mul(s,3n),A.left(v,6n,9n,{==}),
      M.trans(Nat.mul(v,9n),r,Nat.mul(s,3n),
        %P.zero(r) : M.Le(Nat.mul(v,9n),_) small,
        M.trans(r,Nat.mul(r,2n),Nat.mul(s,3n),
          %N.one(r) : M.Le(_,Nat.mul(r,2n)) A.left(r,1n,2n,{==}),rest))))

def polynomial(+n: Nat,+j: Nat,+s: Nat,+x: Nat,h: H.Polynomial(n,j,s,1n,9n,x)) ->
  M.Le(Nat.mul(x,2n),Nat.mul(s,3n)):
  match n:
    case 0n:
      %Equal.sym(Nat,x,0n,h) : M.Le(Nat.mul(_,2n),Nat.mul(s,3n))
      M.zero(Nat.mul(s,3n))
    case 1n+k:
      (+r,a) = h
      (+u,b) = a
      (+v,c) = b
      (prev,d) = c
      (coefficient,e) = d
      (low,_) = coefficient
      (product,eq) = e
      (small,_) = product
      +den = Nat.add(1n,Nat.double(j))
      %Equal.sym(Nat,x,Nat.add(u,v),eq) : M.Le(Nat.mul(_,2n),Nat.mul(s,3n))
      %Equal.sym(Nat,Nat.mul(Nat.add(u,v),2n),Nat.add(Nat.mul(u,2n),Nat.mul(v,2n)),M.distribute(u,v,2n)) :
        M.Le(_,Nat.mul(s,3n))
      %Equal.sym(Nat,Nat.mul(s,3n),Nat.add(s,Nat.mul(s,2n)),P.mul_succ(s,2n)) :
        M.Le(Nat.add(Nat.mul(u,2n),Nat.mul(v,2n)),_)
      %P.comm(Nat.mul(s,2n),s) : M.Le(Nat.add(Nat.mul(u,2n),Nat.mul(v,2n)),_)
      M.sum(Nat.mul(u,2n),Nat.mul(s,2n),Nat.mul(v,2n),s,
        A.right(u,s,2n,M.trans(u,Nat.mul(u,den),s,
          %N.one(u) : M.Le(_,Nat.mul(u,den)) A.left(u,1n,den,M.zero(Nat.double(j))),low)),
        tail(s,v,r,small,polynomial(k,1n+j,s,r,prev)))

def upper(+p: Nat,+x: Nat,h: H.Odd(p,1n,3n,x)) -> M.Le(x,R.pow(p)):
  (+r,both) = h
  (poly,quot) = both
  (low,_) = quot
  G.factor(x,R.pow(p),3n,{==},
    M.trans(Nat.mul(x,3n),Nat.mul(r,2n),Nat.mul(R.pow(p),3n),
      %Equal.sym(Nat,Nat.mul(r,2n),Nat.double(r),D.twice(r)) : M.Le(Nat.mul(x,3n),_)
      %P.zero(r) : M.Le(Nat.mul(x,3n),Nat.double(_)) low,
      polynomial(H.terms(p),0n,R.pow(p),r,poly)))

def bound(+p: Nat) -> M.Le(B.value(L.log_two(p)),R.pow(p)):
  upper(p,B.value(L.log_two(p)),H.odd(p,Y.one(),B.encode(3n),{==}))

# The first coefficient has denominator one. Keeping it alone
# gives floor(2 S / 3) <= x, equivalently 2 S < 3 (x + 1).
def first(+n: Nat,+s: Nat,+x: Nat,h: H.Polynomial(1n+n,0n,s,1n,9n,x)) ->
  M.Le(s,x):
  (_,a) = h
  (+u,b) = a
  (+v,c) = b
  (_,d) = c
  (coefficient,e) = d
  (_,high) = coefficient
  (_,eq) = e
  %Equal.sym(Nat,x,Nat.add(u,v),eq) : M.Le(s,_)
  M.trans(s,u,Nat.add(u,v),
    %N.one(u) : M.Le(s,_) high,
    M.append(u,v))

def lower(+p: Nat,+x: Nat,h: H.Odd(p,1n,3n,x)) ->
  M.Le(1n+Nat.double(R.pow(p)),Nat.mul(1n+x,3n)):
  (+r,both) = h
  (poly,quot) = both
  (_,high) = quot
  M.trans(1n+Nat.double(R.pow(p)),1n+Nat.double(r),Nat.mul(1n+x,3n),
    R.twice(R.pow(p),r,first(Nat.div(p,3n),R.pow(p),r,poly)),
    %P.zero(r) : M.Le(1n+Nat.double(_),Nat.mul(1n+x,3n)) high)

def floor_bound(+p: Nat) ->
  M.Le(1n+Nat.double(R.pow(p)),Nat.mul(1n+B.value(L.log_two(p)),3n)):
  lower(p,B.value(L.log_two(p)),H.odd(p,Y.one(),B.encode(3n),{==}))
