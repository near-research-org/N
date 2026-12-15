import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ./character.bend as H
import ./cyclic.bend as C
import ./positive.bend as N
import ./units.bend as U

# Accumulate a window of n values starting at residue a.
def sum(~X: Data,~f: @+v:X -> @+i:Nat -> Nat,
        +p: B.Bits,+v: X,+a: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++k: Nat.add(f(v,C.red(p,Nat.add(a,k))),sum(~X,~f,p,v,a,k))

def slide(~X: Data,~f: @+v:X -> @+i:Nat -> Nat,
          +p: B.Bits,+v: X,+a: Nat,+n: Nat) ->
  {sum(~X,~f,p,v,a,1n+n) == Nat.add(f(v,C.red(p,a)),sum(~X,~f,p,v,1n+a,n)) : Nat}:
  match n:
    case 0n:
      %P.zero(a) : {sum(~X,~f,p,v,a,1n) == Nat.add(f(v,C.red(p,_)),0n) : Nat}
      {==}
    case 1n++k:
      +x = f(v,C.red(p,1n+Nat.add(a,k)))
      +y = f(v,C.red(p,a))
      +z = sum(~X,~f,p,v,1n+a,k)
      +l = sum(~X,~f,p,v,a,2n+k)
      %P.swap(x,y,z) : {l == _ : Nat}
      %slide(~X,~f,p,v,a,k) : {l == Nat.add(x,_) : Nat}
      %P.succ(a,k) : {l == Nat.add(f(v,C.red(p,_)),sum(~X,~f,p,v,a,1n+k)) : Nat}
      {==}

# In a full period the incoming value equals the outgoing value.
def rotate(~X: Data,~f: @+v:X -> @+i:Nat -> Nat,
           +p: B.Bits,+v: X,+a: Nat) ->
  {sum(~X,~f,p,v,a,N.value(p)) == sum(~X,~f,p,v,0n,N.value(p)) : Nat}:
  match a:
    case 0n: {==}
    case 1n++k:
      +n = N.value(p)
      +x = f(v,C.red(p,k))
      +y = sum(~X,~f,p,v,1n+k,n)
      +z = sum(~X,~f,p,v,0n,n)
      U.cancel(x,y,z,
        %slide(~X,~f,p,v,k,n) : {_ == Nat.add(x,z) : Nat}
        %rotate(~X,~f,p,v,k) : {sum(~X,~f,p,v,k,1n+n) == Nat.add(x,_) : Nat}
        %H.wrap(p,k) : {sum(~X,~f,p,v,k,1n+n) == Nat.add(f(v,_),sum(~X,~f,p,v,k,n)) : Nat}
        {==})
