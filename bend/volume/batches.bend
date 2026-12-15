import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/proof.bend as P
import ../adder/check.bend as A
import ../adder/monotone.bend as M
import ../math/isqrt.bend as I
import ../math/rational.bend as Q
import ../primes/division.bend as D
import ../primes/euclid.bend as E
import ./cost.bend as K
import ./cost_proof.bend as C

def nil(+a: Nat) -> {Nat.mul(a,0n) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+n: nil(n)

def flip(+a: Nat,+b: Nat) -> {Nat.mul(a,b) == Nat.mul(b,a) : Nat}:
  match b:
    case 0n: nil(a)
    case 1n+n:
      %flip(a,n) : {Nat.mul(a,1n+n) == Nat.add(a,_) : Nat}
      P.mul_succ(a,n)

def count(q: Nat,r: Nat) -> Nat: B.put(Bool.not(Nat.is_le(r,0n)),q)

def first(+r: Nat,+j: Nat) -> M.Le(count(0n,r),1n+j):
  match r:
    case 0n: {==}
    case 1n+s: M.zero(j)

def step(+i: Nat,+r: Nat,+j: Nat,h: M.Le(count(i,r),j)) -> M.Le(count(1n+i,r),1n+j):
  match r:
    case 0n: h
    case 1n+s: h

# Cancel one full batch on each side until only the remainder remains.
def least(+q: Nat,+r: Nat,+p: Nat,+k: Nat,
    h: M.Le(Nat.add(Nat.mul(q,1n+p),r),Nat.mul(k,1n+p))) ->
    M.Le(count(q,r),k):
  match q k:
    case 0n 0n:
      %Equal.sym(Bool,Nat.is_le(r,0n),True{},h) : M.Le(B.put(Bool.not(_),0n),0n)
      {==}
    case 0n 1n+j:
      first(r,j)
    case 1n+i 0n: M.impossible(M.Le(count(1n+i,r),0n),h)
    case 1n+i 1n+j:
      step(i,r,j,least(i,r,p,j,I.cancel(1n+p,Nat.add(Nat.mul(i,1n+p),r),Nat.mul(j,1n+p),
        %P.assoc(1n+p,Nat.mul(i,1n+p),r) : M.Le(_,Nat.mul(1n+j,1n+p))
        h)))

def enough(+q: Nat,+r: Nat,+p: Nat,h: M.Le(r,p)) ->
    M.Le(Nat.add(Nat.mul(q,1n+p),r),Nat.mul(count(q,r),1n+p)):
  match r:
    case 0n:
      +a = Nat.mul(q,1n+p)
      %Equal.sym(Nat,Nat.add(a,0n),a,P.zero(a)) : M.Le(_,a)
      M.same(a)
    case 1n+s:
      +a = Nat.mul(q,1n+p)
      %Equal.sym(Nat,Nat.add(1n+p,a),Nat.add(a,1n+p),P.comm(1n+p,a)) : M.Le(Nat.add(a,1n+s),_)
      M.sum(a,a,1n+s,1n+p,M.same(a),M.more(1n+s,p,h))

def rounded(+s: D.QR) ->
  {B.value(K.rounded(s)) == count(B.value(D.quotient(s)),B.value(D.remainder(s))) : Nat}:
  match s:
    case D.Divided{+q,+r}:
      %O.le_ok(r,B.End{}) :
        {B.value(K.rounded(D.Divided{q,r})) == B.put(Bool.not(_),B.value(q)) : Nat}
      P.bump(q,Bool.not(O.le(r,B.End{})))

def Bound(+n: Nat,+c: Nat,+b: Nat,k: Nat) -> Type:
  M.Le(n,Nat.mul(c,k)) -> (M.Le(n,Nat.mul(c,b)) & M.Le(b,k))

def natural(+q: Nat,+r: Nat,+p: Nat,+k: Nat,h: M.Le(r,p)) ->
    Bound(Nat.add(Nat.mul(q,1n+p),r),1n+p,count(q,r),k):
  +n = Nat.add(Nat.mul(q,1n+p),r)
  +b = count(q,r)
  %flip(k,1n+p) : (M.Le(n,_) -> (M.Le(n,Nat.mul(1n+p,b)) & M.Le(b,k)))
  %flip(b,1n+p) : (M.Le(n,Nat.mul(k,1n+p)) -> (M.Le(n,_) & M.Le(b,k)))
  j => (enough(q,r,p,h),least(q,r,p,k,j))

def divide(+x: B.Bits,+p: B.Bits,+k: Nat) ->
    Bound(B.value(x),1n+B.value(p),B.value(K.rounded(D.divide(x,p))),k):
  +s = D.divide(x,p)
  +q = B.value(D.quotient(s))
  +r = B.value(D.remainder(s))
  +c: Nat = 1n+B.value(p)
  %Equal.sym(Nat,B.value(K.rounded(s)),count(q,r),rounded(s)) : Bound(B.value(x),c,_,k)
  %Equal.sym(Nat,B.value(x),Nat.add(Nat.mul(q,c),r),E.reconstruction(x,p)) : Bound(_,c,count(q,r),k)
  natural(q,r,B.value(p),k,E.remainder_bound(x,p))

def restore(+n: Nat) -> {1n+Nat.sub(1n+n,1n) == 1n+n : Nat}:
  %E.sub_zero(n) : {1n+Nat.sub(1n+n,1n) == 1n+_ : Nat}
  {==}

def capacity(+d: Nat,h: M.Le(1n,d)) ->
    {1n+B.value(O.sub(K.capacity(d),B.encode(1n))) == Nat.mul(3n,d) : Nat}:
  match d:
    case 0n: M.impossible({1n+B.value(O.sub(K.capacity(0n),B.encode(1n))) == 0n : Nat},h)
    case 1n+n:
      +c = K.capacity(1n+n)
      +m = Nat.mul(3n,1n+n)
      %Equal.sym(Nat,B.value(O.sub(c,B.encode(1n))),Nat.sub(B.value(c),1n),O.sub_ok(c,B.encode(1n))) :
        {1n+_ == m : Nat}
      %Equal.sym(Nat,B.value(c),m,A.times(3n,1n+n)) : {1n+Nat.sub(_,1n) == m : Nat}
      restore(Nat.add(n,Nat.mul(2n,1n+n)))

def bound(+d: Nat,+v: Nat,+t: Nat,+k: Nat,positive: M.Le(1n,d)) ->
    Bound(Nat.mul(t,v),Nat.mul(3n,d),B.value(K.batches(d,v,t)),k):
  +b = B.value(K.batches(d,v,t))
  %A.times(t,v) : Bound(_,Nat.mul(3n,d),b,k)
  %capacity(d,positive) : Bound(B.value(K.columns(t,v)),_,b,k)
  divide(K.columns(t,v),O.sub(K.capacity(d),B.encode(1n)),k)

def ceiling(+d: Nat,+v: Nat,+t: Nat,+k: Nat,positive: M.Le(1n,d),
    h: M.Le(Nat.mul(t,v),Nat.mul(Nat.mul(3n,d),k))) ->
    ({K.fits(d,v,t,K.batches(d,v,t)) == True{} : Bool} & M.Le(B.value(K.batches(d,v,t)),k)):
  +b = K.batches(d,v,t)
  %Equal.sym(Bool,K.fits(d,v,t,b),Nat.is_le(Nat.mul(t,v),Nat.mul(Nat.mul(3n,d),B.value(b))),C.size(d,v,t,b)) :
    ({_ == True{} : Bool} & M.Le(B.value(b),k))
  bound(d,v,t,k,positive)(h)

def powers(+a: Nat,+b: Nat,h: M.Le(a,b)) -> M.Le(C.two(a),C.two(b)):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j:
      +y = C.two(j)
      %P.twice(y) : M.Le(1n,_)
      M.trans(1n,y,Nat.add(y,y),powers(0n,j,M.zero(j)),M.append(y,y))
    case 1n+i 0n: M.impossible(M.Le(C.two(1n+i),1n),h)
    case 1n+i 1n+j:
      +x = C.two(i)
      +y = C.two(j)
      %P.twice(x) : M.Le(_,Nat.double(y))
      %P.twice(y) : M.Le(Nat.add(x,x),_)
      M.twice(Nat.is_le(x,y),powers(i,j,h),M.Le(Nat.add(x,x),Nat.add(y,y)),
        l => r => M.sum(x,y,x,y,l,r))

def cheaper(+x: Q.Q,+a: Nat,+b: Nat,h: M.Le(a,b),
    w: {C.ceiling(x,b) == True{} : Bool}) -> {C.ceiling(x,a) == True{} : Bool}:
  match x:
    case Q.Ratio{p,+n,+e}:
      +m: Nat = 1n+B.value(e)
      +z = B.value(n)
      M.trans(Nat.add(Nat.mul(C.two(a),m),z),Nat.add(Nat.mul(C.two(b),m),z),Nat.add(B.value(p),m),
        M.sum(Nat.mul(C.two(a),m),Nat.mul(C.two(b),m),z,z,
          M.product(C.two(a),C.two(b),m,m,powers(a,b,h),M.same(m)),M.same(z)),w)

def accept_bound(+d: Nat,+v: Nat,+t: Nat,+x: Q.Q,+k: Nat,+b: B.Bits,
    h: ({K.fits(d,v,t,b) == True{} : Bool} & M.Le(B.value(b),k)),
    w: {K.within(x,B.encode(k)) == True{} : Bool}) ->
    {K.accepts(d,v,t,x,b) == True{} : Bool}:
  (f,l) = h
  %Equal.sym(Bool,K.fits(d,v,t,b),True{},f) : {(_ && K.within(x,b)) == True{} : Bool}
  %Equal.sym(Bool,K.within(x,b),C.ceiling(x,B.value(b)),C.price(x,b)) : {_ == True{} : Bool}
  cheaper(x,B.value(b),k,l,
    %P.encode(k) : {C.ceiling(x,_) == True{} : Bool}
    %C.price(x,B.encode(k)) : {_ == True{} : Bool}
    w)

def accepts(+d: Nat,+v: Nat,+t: Nat,+x: Q.Q,+k: Nat,positive: M.Le(1n,d),
    h: M.Le(Nat.mul(t,v),Nat.mul(Nat.mul(3n,d),k)),
    w: {K.within(x,B.encode(k)) == True{} : Bool}) ->
    {K.accepts(d,v,t,x,K.batches(d,v,t)) == True{} : Bool}:
  accept_bound(d,v,t,x,k,K.batches(d,v,t),ceiling(d,v,t,k,positive,h),w)
