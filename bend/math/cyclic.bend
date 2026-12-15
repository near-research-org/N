import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../primes/euclid.bend as E
import ./positive.bend as N
import ./products.bend as A
import ./radix.bend as X
import ./reduce_again.bend as R

# The period is 1 + value(p). Each reduction uses binary division.
def red(+p: B.Bits,+x: Nat) -> Nat: X.digit(B.encode(x),p)
def quot(+p: B.Bits,+x: Nat) -> Nat: B.value(X.quotient(B.encode(x),p))
def bound(+p: B.Bits,+x: Nat) -> M.Le(red(p,x),B.value(p)):
  E.remainder_bound(B.encode(x),p)
def exact(+p: B.Bits,+x: Nat) ->
  {Nat.add(red(p,x),Nat.mul(quot(p,x),N.value(p))) == x : Nat}:
  %P.encode(x) : {Nat.add(red(p,x),Nat.mul(quot(p,x),N.value(p))) == _ : Nat}
  E.exact(B.encode(x),p)

def unique(+p: B.Bits,+x: Nat,+r: Nat,+q: Nat,h: M.Le(r,B.value(p)),
           eq: {Nat.add(r,Nat.mul(q,N.value(p))) == x : Nat}) ->
  {red(p,x) == r : Nat}:
  +a = red(p,x)
  +b = quot(p,x)
  +l = Nat.add(a,Nat.mul(b,N.value(p)))
  R.first(a,r,b,q,X.split(B.value(p),b,q,a,r,bound(p,x),h,
    %Equal.sym(Nat,Nat.add(r,Nat.mul(q,N.value(p))),x,eq) : {l == _ : Nat}
    exact(p,x)))

def small(+p: B.Bits,+x: Nat,h: M.Le(x,B.value(p))) -> {red(p,x) == x : Nat}:
  unique(p,x,x,0n,h,P.zero(x))
def period(+p: B.Bits,+x: Nat) -> {red(p,Nat.mul(x,N.value(p))) == 0n : Nat}:
  unique(p,Nat.mul(x,N.value(p)),0n,x,M.zero(B.value(p)),{==})

def shift(+p: B.Bits,+x: Nat,+k: Nat) ->
  {red(p,Nat.add(x,Nat.mul(k,N.value(p)))) == red(p,x) : Nat}:
  +m = N.value(p)
  +r = red(p,x)
  +q = quot(p,x)
  +l = Nat.add(r,Nat.mul(Nat.add(q,k),m))
  unique(p,Nat.add(x,Nat.mul(k,m)),r,Nat.add(q,k),bound(p,x),
    %exact(p,x) : {l == Nat.add(_,Nat.mul(k,m)) : Nat}
    %Equal.sym(Nat,Nat.mul(Nat.add(q,k),m),Nat.add(Nat.mul(q,m),Nat.mul(k,m)),M.distribute(q,k,m)) :
      {Nat.add(r,_) == Nat.add(Nat.add(r,Nat.mul(q,m)),Nat.mul(k,m)) : Nat}
    Equal.sym(Nat,Nat.add(Nat.add(r,Nat.mul(q,m)),Nat.mul(k,m)),Nat.add(r,Nat.add(Nat.mul(q,m),Nat.mul(k,m))),
      P.assoc(r,Nat.mul(q,m),Nat.mul(k,m))))

def add_right(+p: B.Bits,+x: Nat,+y: Nat) -> {red(p,Nat.add(x,red(p,y))) == red(p,Nat.add(x,y)) : Nat}:
  +a = Nat.add(x,red(p,y))
  +q = quot(p,y)
  +z = Nat.mul(q,N.value(p))
  %exact(p,y) : {red(p,a) == red(p,Nat.add(x,_)) : Nat}
  %P.assoc(x,red(p,y),z) : {red(p,a) == red(p,_) : Nat}
  Equal.sym(Nat,red(p,Nat.add(a,z)),red(p,a),shift(p,a,q))

def add_left(+p: B.Bits,+x: Nat,+y: Nat) -> {red(p,Nat.add(red(p,x),y)) == red(p,Nat.add(x,y)) : Nat}:
  %P.comm(y,red(p,x)) : {red(p,_) == red(p,Nat.add(x,y)) : Nat}
  %P.comm(y,x) : {red(p,Nat.add(y,red(p,x))) == red(p,_) : Nat}
  add_right(p,y,x)

def mul_right(+p: B.Bits,+x: Nat,+y: Nat) -> {red(p,Nat.mul(x,red(p,y))) == red(p,Nat.mul(x,y)) : Nat}:
  +a = Nat.mul(x,red(p,y))
  +q = quot(p,y)
  +m = N.value(p)
  +z = Nat.mul(q,m)
  %exact(p,y) : {red(p,a) == red(p,Nat.mul(x,_)) : Nat}
  %Equal.sym(Nat,Nat.mul(x,Nat.add(red(p,y),z)),Nat.add(a,Nat.mul(x,z)),P.add_right(x,red(p,y),z)) :
    {red(p,a) == red(p,_) : Nat}
  %A.assoc(x,q,m) : {red(p,a) == red(p,Nat.add(a,_)) : Nat}
  Equal.sym(Nat,red(p,Nat.add(a,Nat.mul(Nat.mul(x,q),m))),red(p,a),shift(p,a,Nat.mul(x,q)))

def mul_left(+p: B.Bits,+x: Nat,+y: Nat) -> {red(p,Nat.mul(red(p,x),y)) == red(p,Nat.mul(x,y)) : Nat}:
  %A.flip(y,red(p,x)) : {red(p,_) == red(p,Nat.mul(x,y)) : Nat}
  %A.flip(y,x) : {red(p,Nat.mul(y,red(p,x))) == red(p,_) : Nat}
  mul_right(p,y,x)
