import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../adder/order.bend as O
import ./products.bend as A

# A modular inverse with an explicit natural quotient.
def Invertible(+d: Nat,+p: Nat) -> Type:
  &u:Nat -> &k:Nat -> {Nat.mul(d,u) == 1n+Nat.mul(k,p) : Nat}

def one(+p: Nat) -> Invertible(1n,p): (1n,0n,{==})

def combine(+x: Nat,+y: Nat,+p: Nat,+k: Nat,+l: Nat,
            a: {x == 1n+Nat.mul(k,p) : Nat},b: {y == 1n+Nat.mul(l,p) : Nat}) ->
  {Nat.mul(x,y) == 1n+Nat.mul(Nat.add(k,Nat.mul(x,l)),p) : Nat}:
  +c = Nat.mul(l,p)
  +z = Nat.mul(Nat.add(k,Nat.mul(x,l)),p)
  %Equal.sym(Nat,y,1n+c,b) : {Nat.mul(x,_) == 1n+z : Nat}
  %Equal.sym(Nat,Nat.mul(x,1n+c),Nat.add(x,Nat.mul(x,c)),P.mul_succ(x,c)) : {_ == 1n+z : Nat}
  %Equal.sym(Nat,x,1n+Nat.mul(k,p),a) : {Nat.add(_,Nat.mul(x,c)) == 1n+z : Nat}
  %A.assoc(x,l,p) : {1n+Nat.add(Nat.mul(k,p),_) == 1n+z : Nat}
  %M.distribute(k,Nat.mul(x,l),p) : {1n+_ == 1n+z : Nat}
  {==}

def product(+d: Nat,+e: Nat,+p: Nat,a: Invertible(d,p),b: Invertible(e,p)) -> Invertible(Nat.mul(d,e),p):
  (+u,first) = a
  (+k,h) = first
  (+v,second) = b
  (+l,j) = second
  +x = Nat.mul(d,u)
  +z = Nat.mul(Nat.add(k,Nat.mul(x,l)),p)
  (Nat.mul(u,v),Nat.add(k,Nat.mul(x,l)),
    %A.assoc(Nat.mul(d,e),u,v) : {_ == 1n+z : Nat}
    %A.rotate(d,u,e) : {Nat.mul(_,v) == 1n+z : Nat}
    %Equal.sym(Nat,Nat.mul(Nat.mul(x,e),v),Nat.mul(x,Nat.mul(e,v)),A.assoc(x,e,v)) : {_ == 1n+z : Nat}
    combine(x,Nat.mul(e,v),p,k,l,h,j))

def cancel(+n: Nat,+a: Nat,+b: Nat,h: {Nat.add(n,a) == Nat.add(n,b) : Nat}) -> {a == b : Nat}:
  match n:
    case 0n: h
    case 1n+i:
      cancel(i,a,b,Equal.cong(Nat,Nat,t => O.pred(t),1n+Nat.add(i,a),1n+Nat.add(i,b),h))

def apart(-T: Type,+i: Nat,+k: Nat,+r: Nat,
          h: {Nat.mul(i,2n+r) == 1n+Nat.mul(k,2n+r) : Nat}) -> T:
  match i k:
    case 0n +y:
      M.impossible(T,%Equal.sym(Nat,0n,1n+Nat.mul(y,2n+r),h) : M.Le(1n,_) M.zero(Nat.mul(y,2n+r)))
    case 1n+x 0n:
      M.impossible(T,%h : M.Le(2n,_) M.zero(Nat.add(r,Nat.mul(x,2n+r))))
    case 1n+x 1n+y:
      +a = Nat.mul(x,2n+r)
      +b = Nat.mul(y,2n+r)
      apart(T,x,y,r,cancel(2n+r,a,1n+b,
        %Equal.sym(Nat,Nat.add(2n+r,1n+b),1n+Nat.add(2n+r,b),P.succ(2n+r,b)) :
          {Nat.add(2n+r,a) == _ : Nat}
        h))

def exclude(-T: Type,+d: Nat,+m: Nat,+r: Nat,a: Invertible(d,2n+r),
            divides: {d == Nat.mul(m,2n+r) : Nat}) -> T:
  (+u,rest) = a
  (+k,h) = rest
  +p: Nat = 2n+r
  apart(T,Nat.mul(m,u),k,r,
    %A.rotate(m,p,u) : {_ == 1n+Nat.mul(k,p) : Nat}
    %divides : {Nat.mul(_,u) == 1n+Nat.mul(k,p) : Nat}
    h)
