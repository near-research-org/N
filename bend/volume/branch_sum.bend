import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/products.bend as A
import ./sign_orbit.bend as C
import ./signed_sum.bend as D
import ./square.bend as S
import ./weighted.bend as W

# Magnitudes go in the weights. The signs of the coefficients may
# be absorbed into the input vectors. Coordinates share one denominator.
def Vector() -> Data: List<&2,C.Atom>
type Term is Data:
  Branch{w: B.Bits,x: Vector}

def Terms() -> Data: List<&2,Term>
def weight(+t: Term) -> Nat:
  match t:
    case Branch{w,_}: B.value(w)

def entries(+t: Term) -> Vector:
  match t:
    case Branch{_,v}: v

def at(v: Vector,i: Nat) -> C.Atom:
  match v i:
    case Nil{} _: C.num(0n,0n)
    case x <> _ 0n: x
    case _ <> tail 1n+j: at(tail,j)

def size(+t: Term,i: Nat) -> Nat: D.mag(at(entries(t),i))
def mass(ts: Terms) -> Nat: W.mass(~Term,~weight,ts)
def first(i: Nat,ts: Terms) -> Nat: W.first(~Term,~weight,~size,i,ts)
def second(i: Nat,ts: Terms) -> Nat: W.second(~Term,~weight,~size,i,ts)

def sum(+i: Nat,ts: Terms) -> C.Atom:
  match ts:
    case Nil{}: C.num(0n,0n)
    case Branch{w,v} <> rest: D.plus(D.scale(w,at(v,i)),sum(i,rest))

def triangle(+i: Nat,+ts: Terms) -> M.Le(D.mag(sum(i,ts)),first(i,ts)):
  match ts:
    case Nil{}: {==}
    case Branch{+w,+v} <> +tail:
      +x = at(v,i)
      +y = sum(i,tail)
      +u = D.mag(D.scale(w,x))
      +p = Nat.mul(B.value(w),D.mag(x))
      M.trans(D.mag(D.plus(D.scale(w,x),y)),Nat.add(u,D.mag(y)),Nat.add(p,first(i,tail)),
        D.triangle(D.scale(w,x),y),M.sum(u,p,D.mag(y),first(i,tail),D.scaled(w,x),triangle(i,tail)))

def square(+a: Nat,+b: Nat,h: M.Le(a,b)) -> M.Le(S.sq(a),S.sq(b)):
  M.twice(Nat.is_le(a,b),h,M.Le(S.sq(a),S.sq(b)),x => y => M.product(a,b,a,b,x,y))

def scalar(+i: Nat,+ts: Terms) ->
  M.Le(S.sq(D.mag(sum(i,ts))),Nat.mul(mass(ts),second(i,ts))):
  M.trans(S.sq(D.mag(sum(i,ts))),S.sq(first(i,ts)),Nat.mul(mass(ts),second(i,ts)),
    square(D.mag(sum(i,ts)),first(i,ts),triangle(i,ts)),W.cauchy(~Term,~weight,~size,i,ts))

# The first n coordinates have energy norm(n,v). A shaped family
# certifies that this includes every coordinate of every branch.
def norm(n: Nat,+v: Vector) -> Nat:
  match n:
    case 0n: 0n
    case 1n++i: Nat.add(S.sq(D.mag(at(v,i))),norm(i,v))

def energy(n: Nat,+ts: Terms) -> Nat:
  match n:
    case 0n: 0n
    case 1n++i: Nat.add(S.sq(D.mag(sum(i,ts))),energy(i,ts))

def moment(+n: Nat,ts: Terms) -> Nat:
  match ts:
    case Nil{}: 0n
    case +t <> tail: Nat.add(Nat.mul(weight(t),norm(n,entries(t))),moment(n,tail))

def split(+n: Nat,+ts: Terms) ->
  {moment(1n+n,ts) == Nat.add(second(n,ts),moment(n,ts)) : Nat}:
  match ts:
    case Nil{}: {==}
    case +t <> +tail:
      +a = S.sq(size(t,n))
      +b = norm(n,entries(t))
      +x = Nat.mul(weight(t),a)
      +y = Nat.mul(weight(t),b)
      +p = second(n,tail)
      +q = moment(n,tail)
      +r = Nat.add(Nat.add(x,p),Nat.add(y,q))
      %Equal.sym(Nat,moment(1n+n,tail),Nat.add(p,q),split(n,tail)) :
        {Nat.add(Nat.mul(weight(t),Nat.add(a,b)),_) == r : Nat}
      %Equal.sym(Nat,Nat.mul(weight(t),Nat.add(a,b)),Nat.add(x,y),P.add_right(weight(t),a,b)) :
        {Nat.add(_,Nat.add(p,q)) == r : Nat}
      P.interchange(x,y,p,q)

def weighted(+n: Nat,+ts: Terms) -> M.Le(energy(n,ts),Nat.mul(mass(ts),moment(n,ts))):
  match n:
    case 0n: M.zero(Nat.mul(mass(ts),moment(0n,ts)))
    case 1n+i:
      +m = mass(ts)
      +x = second(i,ts)
      +y = moment(i,ts)
      %Equal.sym(Nat,moment(1n+i,ts),Nat.add(x,y),split(i,ts)) : M.Le(energy(1n+i,ts),Nat.mul(m,_))
      %Equal.sym(Nat,Nat.mul(m,Nat.add(x,y)),Nat.add(Nat.mul(m,x),Nat.mul(m,y)),P.add_right(m,x,y)) :
        M.Le(energy(1n+i,ts),_)
      M.sum(S.sq(D.mag(sum(i,ts))),Nat.mul(m,x),energy(i,ts),Nat.mul(m,y),scalar(i,ts),weighted(i,ts))
