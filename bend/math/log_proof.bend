import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../primes/division.bend as D
import ../primes/euclid.bend as E
import ./floor.bend as G
import ./range.bend as R
import ./isqrt.bend as I
import ./dyadic.bend as Y
import ./log.bend as L

# The certificate is expressed entirely in naturals. Every coefficient
# is bracketed between consecutive integers, as is each scaled product.
def Polynomial(n: Nat,+j: Nat,+s: Nat,+a: Nat,+b: Nat,x: Nat) -> Type:
  match n:
    case 0n: {x == 0n : Nat}
    case 1n+k:
      &r:Nat -> &u:Nat -> &v:Nat ->
        (Polynomial(k,1n+j,s,a,b,r) &
        (G.Quotient(u,1n+Nat.double(j),s) &
        (G.Quotient(v,b,Nat.mul(a,r)) & {x == Nat.add(u,v) : Nat})))

def horner(+n: Nat,+j: Nat,+s: B.Bits,+a: B.Bits,+b: B.Bits) ->
  Polynomial(n,j,B.value(s),B.value(a),1n+B.value(b),B.value(L.horner(n,j,s,a,b))):
  match n:
    case 0n: {==}
    case 1n+k:
      +r = L.horner(k,1n+j,s,a,b)
      +d = B.encode(Nat.double(j))
      +u = L.quotient(s,d)
      +v = L.quotient(B.mul(a,r),b)
      (B.value(r),B.value(u),B.value(v),(horner(k,1n+j,s,a,b),
        (%P.encode(Nat.double(j)) : G.Quotient(B.value(u),1n+_,B.value(s))
         G.divide(s,d),
         (%P.mul(a,r) : G.Quotient(B.value(v),1n+B.value(b),_)
          G.divide(B.mul(a,r),b),P.add(u,v)))))

def terms(p: Nat) -> Nat: 1n+Nat.div(p,3n)

def Odd(+p: Nat,+a: Nat,+b: Nat,x: Nat) -> Type:
  &v:Nat -> (Polynomial(terms(p),0n,R.pow(p),I.sq(a),I.sq(b),v) &
             G.Quotient(x,b,Nat.double(Nat.mul(a,v))))

def squared(+x: B.Bits,h: M.Le(1n,B.value(x))) ->
  {1n+B.value(L.prev(B.mul(x,x))) == I.sq(B.value(x)) : Nat}:
  +v = B.value(x)
  +y = B.mul(x,x)
  %P.mul(x,x) : {1n+B.value(L.prev(y)) == _ : Nat}
  G.previous(y,
    %Equal.sym(Nat,B.value(y),I.sq(v),P.mul(x,x)) : M.Le(1n,_)
    M.twice(Nat.is_le(1n,v),h,M.Le(1n,I.sq(v)),a => b => M.product(1n,v,1n,v,a,b)))

def odd(+p: Nat,+a: B.Bits,+b: B.Bits,h: M.Le(1n,B.value(b))) ->
  Odd(p,B.value(a),B.value(b),B.value(L.ratio(p,a,b))):
  +d = L.prev(B.mul(b,b))
  +v = L.horner(terms(p),0n,Y.scale(p),B.mul(a,a),d)
  +num = Y.shift(1n,B.mul(a,v))
  +q = B.value(L.quotient(num,L.prev(b)))
  M.twice(Nat.is_le(1n,B.value(b)),h,Odd(p,B.value(a),B.value(b),q),u => w =>
    (B.value(v),(
      %squared(b,u) : Polynomial(terms(p),0n,R.pow(p),I.sq(B.value(a)),_,B.value(v))
      %P.mul(a,a) : Polynomial(terms(p),0n,R.pow(p),_,1n+B.value(d),B.value(v))
      horner(terms(p),0n,Y.scale(p),B.mul(a,a),d),
      %G.previous(b,w) : G.Quotient(q,_,Nat.double(Nat.mul(B.value(a),B.value(v))))
      %P.mul(a,v) : G.Quotient(q,1n+B.value(L.prev(b)),Nat.double(_))
      G.divide(num,L.prev(b)))))

def number(+p: Nat,+x: B.Bits,+s: B.Bits,h: M.Le(1n,B.value(x))) ->
  Odd(p,Nat.sub(B.value(x),B.value(s)),Nat.add(B.value(x),B.value(s)),
      B.value(L.ratio(p,D.trim(O.sub(x,s)),B.add(x,s)))):
  +a = D.trim(O.sub(x,s))
  +b = B.add(x,s)
  +q = B.value(L.ratio(p,a,b))
  +v = Nat.sub(B.value(x),B.value(s))
  %P.add(x,s) : Odd(p,v,_,q)
  %O.sub_ok(x,s) : Odd(p,_,B.value(b),q)
  %E.trim(O.sub(x,s)) : Odd(p,_,B.value(b),q)
  odd(p,a,b,
    %Equal.sym(Nat,B.value(b),Nat.add(B.value(x),B.value(s)),P.add(x,s)) : M.Le(1n,_)
    M.trans(1n,B.value(x),Nat.add(B.value(x),B.value(s)),h,M.append(B.value(x),B.value(s))))

def Reduced(+p: Nat,+n: Nat,+s: Nat,q: Nat) -> Type:
  Odd(p,Nat.sub(1n+n,s),Nat.add(1n+n,s),q)

def small(+p: Nat,+n: B.Bits,+s: B.Bits) ->
  Reduced(p,B.value(n),B.value(s),
    B.value(L.ratio(p,D.trim(O.sub(L.next(n),s)),B.add(L.next(n),s)))):
  +x = L.next(n)
  +q = B.value(L.ratio(p,D.trim(O.sub(x,s)),B.add(x,s)))
  %P.bump(n,True{}) : Odd(p,Nat.sub(_,B.value(s)),Nat.add(1n+B.value(n),B.value(s)),q)
  %P.bump(n,True{}) : Odd(p,Nat.sub(B.value(x),B.value(s)),Nat.add(_,B.value(s)),q)
  number(p,x,s,
    %Equal.sym(Nat,B.value(x),1n+B.value(n),P.bump(n,True{})) : M.Le(1n,_)
    M.zero(B.value(n)))

# The exponent, log(2) sample and reduced sample are supplied by
# the actual computation. Only n (the predecessor) and precision are free.
def Log(+p: Nat,+n: Nat,y: Nat) -> Type:
  &e:Nat -> &u:Nat -> &v:Nat ->
    (R.Range(n,e) &
    (M.Le(R.triple(Nat.sub(1n+n,R.pow(e))),Nat.add(1n+n,R.pow(e))) &
    (Odd(p,1n,3n,u) & (Reduced(p,n,R.pow(e),v) &
      {y == Nat.add(Nat.mul(e,u),v) : Nat}))))

def ratio(+n: Nat,+e: Nat,h: R.Range(n,e)) ->
  M.Le(R.triple(Nat.sub(1n+n,R.pow(e))),Nat.add(1n+n,R.pow(e))):
  (l,r) = h
  R.reduced(1n+n,R.pow(e),l,r)

def log(+p: Nat,+n: B.Bits) -> Log(p,B.value(n),B.value(L.log(p,n))):
  +e = L.floor_log2(n)
  +s = Y.scale(e)
  +x = L.next(n)
  +u = L.log_two(p)
  +v = L.ratio(p,D.trim(O.sub(x,s)),B.add(x,s))
  +y = B.value(L.log(p,n))
  (e,B.value(u),B.value(v),(R.floor_log2(n),
    (ratio(B.value(n),e,R.floor_log2(n)),
     (odd(p,Y.one(),B.encode(3n),{==}),
      (small(p,n,s),
       %P.encode(e) : {y == Nat.add(Nat.mul(_,B.value(u)),B.value(v)) : Nat}
       %P.mul(B.encode(e),u) : {y == Nat.add(_,B.value(v)) : Nat}
       P.add(B.mul(B.encode(e),u),v))))))
