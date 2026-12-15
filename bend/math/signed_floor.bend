import Base
import ./positive.bend as N
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/peak.bend as K
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./floor.bend as F
import ./log.bend as L
import ./isqrt.bend as I
import ./products.bend as A

# The divisor is 1+t. Negative differences require rounding the absolute
# value up. Adding t before division preserves exact negative integers.
def sign(a: Nat,b: Nat) -> Bool: O.le(B.encode(b),B.encode(a))
def diff(a: Nat,b: Nat) -> B.Bits: O.sub(B.encode(a),B.encode(b))
def div(x: B.Bits,t: Nat) -> Nat: B.value(L.quotient(x,B.encode(t)))

def pos(ok: Bool,a: Nat,b: Nat,t: Nat) -> Nat:
  match ok:
    case True{}: div(diff(a,b),t)
    case False{}: 0n

def neg(ok: Bool,a: Nat,b: Nat,+t: Nat) -> Nat:
  match ok:
    case True{}: 0n
    case False{}: div(B.add(diff(b,a),B.encode(t)),t)

def up(+a: Nat,+b: Nat,t: Nat) -> Nat: pos(sign(a,b),a,b,t)
def down(+a: Nat,+b: Nat,t: Nat) -> Nat: neg(sign(a,b),a,b,t)

def Floor(+a: Nat,+b: Nat,+t: Nat,+u: Nat,+v: Nat) -> Type:
  (M.Le(Nat.add(Nat.mul(1n+t,u),b),Nat.add(Nat.mul(1n+t,v),a)) &
   M.Le(1n+Nat.add(Nat.mul(1n+t,v),a),Nat.add(Nat.mul(1n+t,1n+u),b)))

def test(+a: Nat,+b: Nat) -> {Nat.is_le(b,a) == sign(a,b) : Bool}:
  %P.encode(a) : {Nat.is_le(b,_) == sign(a,b) : Bool}
  %P.encode(b) : {Nat.is_le(_,B.value(B.encode(a))) == sign(a,b) : Bool}
  K.test(B.encode(b),B.encode(a))

def restore(+a: Nat,+b: Nat,h: M.Le(b,a)) ->
  {Nat.add(B.value(diff(a,b)),b) == a : Nat}:
  %K.restore(b,a,h) : {Nat.add(B.value(diff(a,b)),b) == _ : Nat}
  %P.comm(Nat.sub(a,b),b) : {Nat.add(B.value(diff(a,b)),b) == _ : Nat}
  %P.encode(b) : {Nat.add(B.value(diff(a,b)),b) == Nat.add(Nat.sub(a,_),b) : Nat}
  %P.encode(a) : {Nat.add(B.value(diff(a,b)),b) == Nat.add(Nat.sub(_,B.value(B.encode(b))),b) : Nat}
  %O.sub_ok(B.encode(a),B.encode(b)) : {Nat.add(B.value(diff(a,b)),b) == Nat.add(_,b) : Nat}
  {==}

def divide(+x: B.Bits,+t: Nat) -> F.Quotient(div(x,t),1n+t,B.value(x)):
  %P.encode(t) : F.Quotient(div(x,t),1n+_,B.value(x))
  F.divide(x,B.encode(t))

def forward(+x: Nat,+b: Nat,+t: Nat,+u: Nat,h: F.Quotient(u,1n+t,x)) ->
  Floor(Nat.add(x,b),b,t,u,0n):
  (lo,hi) = h
  +d = Nat.add(1n,t)
  +a = Nat.add(x,b)
  +p = Nat.mul(u,d)
  +q = Nat.mul(1n+u,d)
  (%A.flip(u,d) : M.Le(Nat.add(_,b),Nat.add(Nat.mul(d,0n),a))
   %Equal.sym(Nat,Nat.mul(d,0n),0n,A.zero(d)) : M.Le(Nat.add(p,b),Nat.add(_,a))
   M.sum(p,x,b,b,lo,M.same(b)),
   %Equal.sym(Nat,Nat.mul(d,0n),0n,A.zero(d)) : M.Le(1n+Nat.add(_,a),Nat.add(Nat.mul(d,1n+u),b))
   %A.flip(1n+u,d) : M.Le(1n+a,Nat.add(_,b))
   M.sum(1n+x,q,b,b,hi,M.same(b)))

def backward(+x: Nat,+a: Nat,+t: Nat,+v: Nat,h: F.Quotient(v,1n+t,Nat.add(x,t))) ->
  Floor(a,Nat.add(x,a),t,0n,v):
  (lo,hi) = h
  +d = Nat.add(1n,t)
  +b = Nat.add(x,a)
  +p = Nat.mul(v,d)
  (%Equal.sym(Nat,Nat.mul(d,0n),0n,A.zero(d)) : M.Le(Nat.add(_,b),Nat.add(Nat.mul(d,v),a))
   %A.flip(v,d) : M.Le(b,Nat.add(_,a))
   M.sum(x,p,a,a,I.cancel(t,x,p,%P.comm(x,t) : M.Le(_,Nat.add(t,p)) hi),M.same(a)),
   %Equal.sym(Nat,Nat.mul(d,1n),d,N.one(d)) : M.Le(1n+Nat.add(Nat.mul(d,v),a),Nat.add(_,b))
   %A.flip(v,d) : M.Le(1n+Nat.add(_,a),Nat.add(d,b))
   %P.assoc(d,x,a) : M.Le(1n+Nat.add(p,a),_)
   M.sum(1n+p,Nat.add(d,x),a,a,%P.comm(x,t) : M.Le(p,_) lo,M.same(a)))

def ceiling(+x: B.Bits,+t: Nat) ->
  F.Quotient(div(B.add(x,B.encode(t)),t),1n+t,Nat.add(B.value(x),t)):
  +v = div(B.add(x,B.encode(t)),t)
  %P.encode(t) : F.Quotient(v,1n+t,Nat.add(B.value(x),_))
  %P.add(x,B.encode(t)) : F.Quotient(v,1n+t,_)
  divide(B.add(x,B.encode(t)),t)

def branch(+a: Nat,+b: Nat,+t: Nat,+ok: Bool,h: {Nat.is_le(b,a) == ok : Bool}) ->
  Floor(a,b,t,pos(ok,a,b,t),neg(ok,a,b,t)):
  match ok:
    case True{}:
      %restore(a,b,h) : Floor(_,b,t,pos(True{},a,b,t),0n)
      forward(B.value(diff(a,b)),b,t,pos(True{},a,b,t),divide(diff(a,b),t))
    case False{}:
      %restore(b,a,K.reverse(b,a,h)) : Floor(a,_,t,0n,neg(False{},a,b,t))
      backward(B.value(diff(b,a)),a,t,neg(False{},a,b,t),ceiling(diff(b,a),t))

def exact(+a: Nat,+b: Nat,+t: Nat) -> Floor(a,b,t,up(a,b,t),down(a,b,t)):
  branch(a,b,t,sign(a,b),test(a,b))

def result(+a: Nat,+b: Nat,+t: Nat,u: Nat,v: Nat) -> Type:
  ({up(a,b,t) == u : Nat} & {down(a,b,t) == v : Nat})

def negative() -> result(2n,9n,2n,0n,3n): ({==},{==})
def negative_multiple() -> result(2n,8n,2n,0n,2n): ({==},{==})
def cancellation() -> result(7n,7n,3n,0n,0n): ({==},{==})
def positive() -> result(9n,2n,2n,2n,0n): ({==},{==})
def unit_divisor() -> result(0n,8n,0n,0n,8n): ({==},{==})
def interval() -> Floor(2n,9n,2n,0n,3n): exact(2n,9n,2n)
