import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/proof.bend as P
import ../primes/division.bend as D
import ../primes/euclid.bend as E
import ./rational.bend as Q
import ./positive.bend as N
import ./reduce.bend as R
import ./units.bend as U

# Count factors of p=2+r. For nonzero x every successful division
# removes at least one significant bit. Zero has no finite order.
def count(fuel: Nat,rest: Nat,q: B.Bits,+pred: B.Bits) -> Nat:
  match fuel rest:
    case 0n _: 0n
    case 1n+k 1n+j: 0n
    case 1n+k 0n:
      +qr = D.divide(q,pred)
      1n+count(k,B.value(D.remainder(qr)),D.quotient(qr),pred)

def order(+x: B.Bits,r: Nat) -> Nat:
  +pred = B.encode(1n+r)
  +qr = D.divide(x,pred)
  count(R.width(D.trim(x)),B.value(D.remainder(qr)),D.quotient(qr),pred)

def denominator(q: Q.Q) -> B.Bits:
  match q:
    case Q.Ratio{_,_,d}: Q.den(d)

def numerator(q: Q.Q) -> B.Bits:
  match q:
    case Q.Ratio{+a,+b,_}: B.add(O.sub(a,b),O.sub(b,a))

def size(q: Q.Q) -> Nat: B.value(denominator(q))

def product_den(+a: B.Bits,+b: B.Bits) ->
  {B.value(Q.den(Q.both(a,b))) == Nat.mul(B.value(Q.den(a)),B.value(Q.den(b))) : Nat}:
  %Equal.sym(Nat,B.value(Q.den(a)),N.value(a),N.exact(a)) : {B.value(Q.den(Q.both(a,b))) == Nat.mul(_,B.value(Q.den(b))) : Nat}
  %Equal.sym(Nat,B.value(Q.den(b)),N.value(b),N.exact(b)) : {B.value(Q.den(Q.both(a,b))) == Nat.mul(N.value(a),_) : Nat}
  %Equal.sym(Nat,B.value(Q.den(Q.both(a,b))),N.value(Q.both(a,b)),N.exact(Q.both(a,b))) :
    {_ == Nat.mul(N.value(a),N.value(b)) : Nat}
  N.both(a,b)

def times(+x: Q.Q,+y: Q.Q) -> {size(Q.mul(x,y)) == Nat.mul(size(x),size(y)) : Nat}:
  match x y:
    case Q.Ratio{_,_,d} Q.Ratio{_,_,e}: product_den(d,e)

def sub(+x: Q.Q,+y: Q.Q) -> {size(Q.sub(x,y)) == Nat.mul(size(x),size(y)) : Nat}:
  match x y:
    case Q.Ratio{_,_,d} Q.Ratio{_,_,e}: product_den(d,e)

def reconstruction(+x: B.Bits,+r: Nat) ->
  {Nat.add(B.value(D.residue(x,B.encode(1n+r))),
    Nat.mul(B.value(D.quotient(D.divide(x,B.encode(1n+r)))),2n+r)) == B.value(x) : Nat}:
  %P.encode(1n+r) : {Nat.add(B.value(D.residue(x,B.encode(1n+r))),
    Nat.mul(B.value(D.quotient(D.divide(x,B.encode(1n+r)))),1n+_)) == B.value(x) : Nat}
  E.exact(x,B.encode(1n+r))

def halt(+steps: Nat,+rest: Nat,+q: B.Bits,+r: Nat,+x: Nat,
         inverse: U.Invertible(x,2n+r),
         eq: {Nat.add(rest,Nat.mul(B.value(q),2n+r)) == x : Nat}) ->
  {count(steps,rest,q,B.encode(1n+r)) == 0n : Nat}:
  match steps rest:
    case 0n _: {==}
    case 1n+k 1n+j: {==}
    case 1n+k 0n:
      +z = Nat.mul(B.value(q),2n+r)
      U.exclude({count(1n+k,0n,q,B.encode(1n+r)) == 0n : Nat},x,B.value(q),r,inverse,
        Equal.sym(Nat,z,x,eq))

def unit(+x: B.Bits,+r: Nat,h: U.Invertible(B.value(x),2n+r)) ->
  {order(x,r) == 0n : Nat}:
  +qr = D.divide(x,B.encode(1n+r))
  halt(R.width(D.trim(x)),B.value(D.remainder(qr)),D.quotient(qr),r,B.value(x),
    h,reconstruction(x,r))

def samples() ->
  ({order(B.encode(40n),0n) == 3n : Nat} &
   ({order(B.encode(45n),1n) == 2n : Nat} &
    {order(B.encode(45n),3n) == 1n : Nat})):
  ({==},({==},{==}))
