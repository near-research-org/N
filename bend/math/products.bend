import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P

def zero(+a: Nat) -> {Nat.mul(a,0n) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+s: zero(s)

def flip(+a: Nat,+b: Nat) -> {Nat.mul(a,b) == Nat.mul(b,a) : Nat}:
  match b:
    case 0n: zero(a)
    case 1n+k:
      %flip(a,k) : {Nat.mul(a,1n+k) == Nat.add(a,_) : Nat}
      P.mul_succ(a,k)

def assoc(+a: Nat,+b: Nat,+c: Nat) ->
  {Nat.mul(Nat.mul(a,b),c) == Nat.mul(a,Nat.mul(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+k:
      %assoc(k,b,c) : {Nat.mul(Nat.mul(1n+k,b),c) == Nat.add(Nat.mul(b,c),_) : Nat}
      M.distribute(b,Nat.mul(k,b),c)

def swap(+a: Nat,+b: Nat,+c: Nat) ->
  {Nat.mul(a,Nat.mul(b,c)) == Nat.mul(b,Nat.mul(a,c)) : Nat}:
  %assoc(b,a,c) : {Nat.mul(a,Nat.mul(b,c)) == _ : Nat}
  %flip(a,b) : {Nat.mul(a,Nat.mul(b,c)) == Nat.mul(_,c) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.mul(a,b),c),Nat.mul(a,Nat.mul(b,c)),assoc(a,b,c))

def rotate(+x: Nat,+y: Nat,+z: Nat) ->
  {Nat.mul(Nat.mul(x,y),z) == Nat.mul(Nat.mul(x,z),y) : Nat}:
  %Equal.sym(Nat,Nat.mul(Nat.mul(x,y),z),Nat.mul(x,Nat.mul(y,z)),assoc(x,y,z)) :
    {_ == Nat.mul(Nat.mul(x,z),y) : Nat}
  %flip(z,y) : {Nat.mul(x,_) == Nat.mul(Nat.mul(x,z),y) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.mul(x,z),y),Nat.mul(x,Nat.mul(z,y)),assoc(x,z,y))

def left(+a: Nat,+b: Nat,+c: Nat,h: M.Le(b,c)) -> M.Le(Nat.mul(a,b),Nat.mul(a,c)):
  M.product(a,a,b,c,M.same(a),h)

def right(+a: Nat,+b: Nat,+c: Nat,h: M.Le(a,b)) -> M.Le(Nat.mul(a,c),Nat.mul(b,c)):
  M.product(a,b,c,c,h,M.same(c))

# Add two costs with the same dimension and scale.
def pool(+d: Nat,+l: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,
         p: M.Le(x,Nat.mul(d,Nat.mul(a,l))),q: M.Le(y,Nat.mul(d,Nat.mul(b,l)))) ->
  M.Le(Nat.add(x,y),Nat.mul(d,Nat.mul(Nat.add(a,b),l))):
  +u = Nat.mul(a,l)
  +v = Nat.mul(b,l)
  +z = Nat.add(x,y)
  %Equal.sym(Nat,Nat.mul(Nat.add(a,b),l),Nat.add(u,v),M.distribute(a,b,l)) :
    M.Le(z,Nat.mul(d,_))
  %Equal.sym(Nat,Nat.mul(d,Nat.add(u,v)),Nat.add(Nat.mul(d,u),Nat.mul(d,v)),P.add_right(d,u,v)) :
    M.Le(z,_)
  M.sum(x,Nat.mul(d,u),y,Nat.mul(d,v),p,q)
