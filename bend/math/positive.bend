import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ./rational.bend as Q

# A positive integer is stored by its predecessor, as in
# 3bf9ddd:nc/nt/grh/rational_slice.n. The bits may have leading zeros.
def value(d: B.Bits) -> Nat: 1n+B.value(d)

def exact(+d: B.Bits) -> {B.value(Q.den(d)) == value(d) : Nat}:
  P.bump(d,True{})

def both(+d: B.Bits,+e: B.Bits) ->
  {value(Q.both(d,e)) == Nat.mul(value(d),value(e)) : Nat}:
  +x = B.value(d)
  +y = B.value(e)
  +v = value(Q.both(d,e))
  %Equal.sym(Nat,Nat.mul(x,1n+y),Nat.add(x,Nat.mul(x,y)),P.mul_succ(x,y)) :
    {v == 1n+Nat.add(y,_) : Nat}
  %P.swap(x,y,Nat.mul(x,y)) : {v == 1n+_ : Nat}
  %exact(d) : {v == 1n+Nat.add(x,Nat.mul(_,y)) : Nat}
  %P.mul(Q.den(d),e) : {v == 1n+Nat.add(x,_) : Nat}
  %P.add(d,B.mul(Q.den(d),e)) : {v == 1n+_ : Nat}
  {==}

def power(+d: B.Bits,n: Nat) -> B.Bits:
  match n:
    case 0n: B.End{}
    case 1n+k: Q.both(d,power(d,k))

def repeat(+d: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 1n
    case 1n+k: Nat.mul(d,repeat(d,k))

def power_ok(+d: B.Bits,+n: Nat) ->
  {value(power(d,n)) == repeat(value(d),n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      %power_ok(d,k) : {value(power(d,1n+k)) == Nat.mul(value(d),_) : Nat}
      both(d,power(d,k))
