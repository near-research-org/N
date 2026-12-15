import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../adder/order.bend as O
import ./rational.bend as Q

def antisym(+a: Nat,+b: Nat) ->
  {(Nat.is_le(a,b) && Nat.is_le(b,a)) == Nat.is_eq(a,b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+y: {==}
    case 1n+x 0n: {==}
    case 1n+x 1n+y: antisym(x,y)

def zero(x: Q.Q) -> Bool:
  match x:
    case Q.Ratio{p,n,d}: Nat.is_eq(B.value(p),B.value(n))

def zero_ok(+x: Q.Q) -> {Q.zero_test(x) == zero(x) : Bool}:
  match x:
    case Q.Ratio{+p,+n,d}:
      %antisym(B.value(p),B.value(n)) : {Q.zero_test(Q.Ratio{p,n,d}) == _ : Bool}
      %O.le_ok(p,n) : {Q.zero_test(Q.Ratio{p,n,d}) == (_ && Nat.is_le(B.value(n),B.value(p))) : Bool}
      %O.le_ok(n,p) : {Q.zero_test(Q.Ratio{p,n,d}) == (O.le(p,n) && _) : Bool}
      {==}

def scale(p: B.Bits,e: B.Bits) -> Nat:
  Nat.mul(B.value(p),1n+B.value(e))

def scale_ok(+p: B.Bits,+e: B.Bits) ->
  {B.value(B.mul(p,Q.den(e))) == scale(p,e) : Nat}:
  %P.bump(e,True{}) : {B.value(B.mul(p,Q.den(e))) == Nat.mul(B.value(p),_) : Nat}
  P.mul(p,Q.den(e))

def rail(p: B.Bits,e: B.Bits,q: B.Bits,d: B.Bits) -> B.Bits:
  B.add(B.mul(p,Q.den(e)),B.mul(q,Q.den(d)))

def cross(p: B.Bits,e: B.Bits,q: B.Bits,d: B.Bits) -> Nat:
  Nat.add(scale(p,e),scale(q,d))

def rail_ok(+p: B.Bits,+e: B.Bits,+q: B.Bits,+d: B.Bits) ->
  {B.value(rail(p,e,q,d)) == cross(p,e,q,d) : Nat}:
  %scale_ok(p,e) : {B.value(rail(p,e,q,d)) == Nat.add(_,scale(q,d)) : Nat}
  %scale_ok(q,d) : {B.value(rail(p,e,q,d)) == Nat.add(B.value(B.mul(p,Q.den(e))),_) : Nat}
  P.add(B.mul(p,Q.den(e)),B.mul(q,Q.den(d)))

# (p-n)/D <= (q-m)/E iff mD + pE <= qD + nE.
def le(x: Q.Q,y: Q.Q) -> Bool:
  match x y:
    case Q.Ratio{p,n,+d} Q.Ratio{q,m,+e}:
      Nat.is_le(cross(m,d,p,e),cross(q,d,n,e))

def le_ok(+x: Q.Q,+y: Q.Q) -> {Q.le(x,y) == le(x,y) : Bool}:
  match x y:
    case Q.Ratio{+p,+n,+d} Q.Ratio{+q,+m,+e}:
      %rail_ok(m,d,p,e) : {O.le(rail(m,d,p,e),rail(q,d,n,e)) == Nat.is_le(_,cross(q,d,n,e)) : Bool}
      %rail_ok(q,d,n,e) : {O.le(rail(m,d,p,e),rail(q,d,n,e)) == Nat.is_le(B.value(rail(m,d,p,e)),_) : Bool}
      O.le_ok(rail(m,d,p,e),rail(q,d,n,e))
