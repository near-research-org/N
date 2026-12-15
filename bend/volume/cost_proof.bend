import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../adder/check.bend as A
import ../adder/order.bend as O
import ../math/rational.bend as Q
import ../math/comparison.bend as M
import ./cost.bend as K

def two(k: Nat) -> Nat:
  match k:
    case 0n: 1n
    case 1n+n: Nat.double(two(n))

def shift(+k: Nat) -> {B.value(K.power(k)) == two(k) : Nat}:
  match k:
    case 0n: {==}
    case 1n+n:
      %shift(n) : {B.value(K.power(1n+n)) == Nat.double(_) : Nat}
      {==}

def size(+d: Nat, +v: Nat, +t: Nat, +k: B.Bits) ->
  {K.fits(d,v,t,k) == Nat.is_le(Nat.mul(t,v),Nat.mul(Nat.mul(3n,d),B.value(k))) : Bool}:
  %A.times(t,v) : {K.fits(d,v,t,k) == Nat.is_le(_,Nat.mul(Nat.mul(3n,d),B.value(k))) : Bool}
  %A.times(3n,d) : {K.fits(d,v,t,k) == Nat.is_le(B.value(K.columns(t,v)),Nat.mul(_,B.value(k))) : Bool}
  %P.mul(K.capacity(d),k) : {K.fits(d,v,t,k) == Nat.is_le(B.value(K.columns(t,v)),_) : Bool}
  O.le_ok(K.columns(t,v),B.mul(K.capacity(d),k))

def left(+e: B.Bits, +n: B.Bits, +k: Nat) ->
  {B.value(B.add(B.mul(K.power(k),Q.den(e)),n)) == Nat.add(Nat.mul(two(k),1n+B.value(e)),B.value(n)) : Nat}:
  %shift(k) :
    {B.value(B.add(B.mul(K.power(k),Q.den(e)),n)) == Nat.add(Nat.mul(_,1n+B.value(e)),B.value(n)) : Nat}
  %M.scale_ok(K.power(k),e) :
    {B.value(B.add(B.mul(K.power(k),Q.den(e)),n)) == Nat.add(_,B.value(n)) : Nat}
  P.add(B.mul(K.power(k),Q.den(e)),n)

def right(+p: B.Bits, +e: B.Bits) ->
  {B.value(B.add(p,Q.den(e))) == Nat.add(B.value(p),1n+B.value(e)) : Nat}:
  %P.bump(e,True{}) : {B.value(B.add(p,Q.den(e))) == Nat.add(B.value(p),_) : Nat}
  P.add(p,Q.den(e))

def ceiling(x: Q.Q, k: Nat) -> Bool:
  match x:
    case Q.Ratio{p,n,+e}:
      Nat.is_le(Nat.add(Nat.mul(two(k),1n+B.value(e)),B.value(n)),Nat.add(B.value(p),1n+B.value(e)))

def price(+x: Q.Q, +k: B.Bits) -> {K.within(x,k) == ceiling(x,B.value(k)) : Bool}:
  match x:
    case Q.Ratio{+p,+n,+e}:
      %left(e,n,B.value(k)) :
        {K.within(Q.Ratio{p,n,e},k) == Nat.is_le(_,Nat.add(B.value(p),1n+B.value(e))) : Bool}
      %right(p,e) :
        {K.within(Q.Ratio{p,n,e},k) == Nat.is_le(B.value(B.add(B.mul(K.power(B.value(k)),Q.den(e)),n)),_) : Bool}
      O.le_ok(B.add(B.mul(K.power(B.value(k)),Q.den(e)),n),B.add(p,Q.den(e)))

def accepts(+d: Nat, +v: Nat, +t: Nat, +x: Q.Q, +k: B.Bits) ->
  {K.accepts(d,v,t,x,k) ==
    (Nat.is_le(Nat.mul(t,v),Nat.mul(Nat.mul(3n,d),B.value(k))) && ceiling(x,B.value(k))) : Bool}:
  %size(d,v,t,k) : {K.accepts(d,v,t,x,k) == (_ && ceiling(x,B.value(k))) : Bool}
  %price(x,k) : {K.accepts(d,v,t,x,k) == (K.fits(d,v,t,k) && _) : Bool}
  {==}
