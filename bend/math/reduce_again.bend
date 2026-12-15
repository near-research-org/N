import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../primes/euclid.bend as E
import ./positive.bend as N
import ./products.bend as A
import ./radix.bend as X
import ./rational.bend as Q

# Regroup the two quotient terms before using uniqueness of the
# remainder. The divisor and the cofactor need not be coprime.
def regroup(+a: Nat,+b: Nat,+k: Nat,+r: Nat,+p: Nat,+s: Nat,h: {p == Nat.mul(k,s) : Nat}) ->
  {Nat.add(Nat.add(r,Nat.mul(b,s)),Nat.mul(a,p)) ==
   Nat.add(r,Nat.mul(Nat.add(b,Nat.mul(a,k)),s)) : Nat}:
  +l = Nat.add(Nat.add(r,Nat.mul(b,s)),Nat.mul(a,p))
  %Equal.sym(Nat,Nat.mul(Nat.add(b,Nat.mul(a,k)),s),Nat.add(Nat.mul(b,s),Nat.mul(Nat.mul(a,k),s)),
    M.distribute(b,Nat.mul(a,k),s)) : {l == Nat.add(r,_) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.mul(a,k),s),Nat.mul(a,Nat.mul(k,s)),A.assoc(a,k,s)) :
    {l == Nat.add(r,Nat.add(Nat.mul(b,s),_)) : Nat}
  %h : {l == Nat.add(r,Nat.add(Nat.mul(b,s),Nat.mul(a,_))) : Nat}
  P.assoc(r,Nat.mul(b,s),Nat.mul(a,p))

def first(+x: Nat,+y: Nat,+a: Nat,+b: Nat,h: ({x == y : Nat} & {a == b : Nat})) ->
  {x == y : Nat}:
  (eq,_) = h
  eq

def digit(+x: B.Bits,+p: B.Bits,+s: B.Bits,+k: Nat,
          h: {N.value(p) == Nat.mul(k,N.value(s)) : Nat}) ->
  {X.digit(B.encode(X.digit(x,p)),s) == X.digit(x,s) : Nat}:
  +z = B.encode(X.digit(x,p))
  +a = B.value(X.quotient(x,p))
  +b = B.value(X.quotient(z,s))
  +c = B.value(X.quotient(x,s))
  +u = X.digit(z,s)
  +v = X.digit(x,s)
  +m = N.value(s)
  +t = Nat.add(b,Nat.mul(a,k))
  +r = Nat.add(v,Nat.mul(c,m))
  first(u,v,t,c,X.split(B.value(s),t,c,u,v,E.remainder_bound(z,s),E.remainder_bound(x,s),
    %regroup(a,b,k,u,N.value(p),m,h) : {_ == r : Nat}
    %Equal.sym(Nat,Nat.add(u,Nat.mul(b,m)),B.value(z),E.exact(z,s)) :
      {Nat.add(_,Nat.mul(a,N.value(p))) == r : Nat}
    %Equal.sym(Nat,B.value(z),X.digit(x,p),P.encode(X.digit(x,p))) :
      {Nat.add(_,Nat.mul(a,N.value(p))) == r : Nat}
    %Equal.sym(Nat,Nat.add(X.digit(x,p),Nat.mul(a,N.value(p))),B.value(x),E.exact(x,p)) : {_ == r : Nat}
    Equal.sym(Nat,r,B.value(x),E.exact(x,s))))

def lower(+s: B.Bits,xs: List<&2,Nat>) -> List<&2,Nat>:
  match xs:
    case Nil{}: []
    case x <> tail: X.digit(B.encode(x),s) <> lower(s,tail)

def matrix(+xs: X.Digits,+p: B.Bits,+s: B.Bits,+k: Nat,
           +h: {N.value(p) == Nat.mul(k,N.value(s)) : Nat}) ->
  {lower(s,X.reduced(p,xs)) == X.reduced(s,xs) : List<&2,Nat>}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +l = lower(s,X.reduced(p,x <> tail))
      %digit(x,p,s,k,h) : {l == _ <> X.reduced(s,tail) : List<&2,Nat>}
      %matrix(tail,p,s,k,h) : {l == X.digit(B.encode(X.digit(x,p)),s) <> _ : List<&2,Nat>}
      {==}

# The two chosen moduli divide (a b)^(1+f) for every f.
def common(a: B.Bits,b: B.Bits,f: Nat) -> B.Bits: N.power(Q.combine(a,b),1n+f)
def rest(a: B.Bits,b: B.Bits,f: Nat) -> Nat: N.repeat(N.value(Q.combine(a,b)),f)
def factor(+a: B.Bits,+b: B.Bits,+f: Nat) ->
  {N.value(common(a,b,f)) == Nat.mul(Nat.mul(N.value(a),N.value(b)),rest(a,b,f)) : Nat}:
  %N.combine(a,b) : {N.value(common(a,b,f)) == Nat.mul(_,rest(a,b,f)) : Nat}
  N.power_ok(Q.combine(a,b),1n+f)

def left(+a: B.Bits,+b: B.Bits,+f: Nat,+xs: X.Digits) ->
  {lower(a,X.reduced(common(a,b,f),xs)) == X.reduced(a,xs) : List<&2,Nat>}:
  +u = N.value(a)
  +v = N.value(b)
  +n = rest(a,b,f)
  +p = N.value(common(a,b,f))
  matrix(xs,common(a,b,f),a,Nat.mul(v,n),
    %A.flip(u,Nat.mul(v,n)) : {p == _ : Nat}
    %A.assoc(u,v,n) : {p == _ : Nat}
    factor(a,b,f))

def right(+a: B.Bits,+b: B.Bits,+f: Nat,+xs: X.Digits) ->
  {lower(b,X.reduced(common(a,b,f),xs)) == X.reduced(b,xs) : List<&2,Nat>}:
  +n = rest(a,b,f)
  matrix(xs,common(a,b,f),b,Nat.mul(N.value(a),n),
    %A.rotate(N.value(a),N.value(b),n) : {N.value(common(a,b,f)) == _ : Nat}
    factor(a,b,f))
