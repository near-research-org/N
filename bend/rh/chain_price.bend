import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/product_log.bend as L
import ../math/products.bend as A
import ../volume/weighted.bend as W
import ../volume/chain_sample.bend as Sample
import ./chain_height.bend as Chain
import ./lift_example.bend as T
import ./normalize.bend as N
import ./short_cost.bend as K

# For any weights x and y on 2 and 3, the three profiles for
# (numerator,denominator,gain) are (0,0), (1,3) and (1,8).
def w(x: Nat,y: Nat,r: Nat,s: Nat) -> Nat: Nat.add(Nat.mul(x,r),Nat.add(Nat.mul(y,s),0n))

def none(+x: Nat,+y: Nat) -> {w(x,y,0n,0n) == 0n : Nat}:
  %Equal.sym(Nat,Nat.mul(x,0n),0n,A.zero(x)) : {Nat.add(_,Nat.add(Nat.mul(y,0n),0n)) == 0n : Nat}
  %Equal.sym(Nat,Nat.mul(y,0n),0n,A.zero(y)) : {Nat.add(_,0n) == 0n : Nat}
  {==}

def row(+x: Nat,+y: Nat,+k: Nat) -> {w(x,y,1n,k) == Nat.add(x,Nat.mul(k,y)) : Nat}:
  %A.flip(y,k) : {w(x,y,1n,k) == Nat.add(x,_) : Nat}
  %P.zero(Nat.mul(y,k)) : {w(x,y,1n,k) == Nat.add(x,_) : Nat}
  %W.one(x) : {w(x,y,1n,k) == Nat.add(_,Nat.add(Nat.mul(y,k),0n)) : Nat}
  {==}

def algebra(+x: Nat,+y: Nat) ->
  {Nat.add(Nat.add(y,y),Nat.mul(2n,Nat.add(x,Nat.mul(3n,y)))) == Nat.add(x,Nat.add(x,Nat.mul(8n,y))) : Nat}:
  +z = Nat.mul(3n,y)
  +a = Nat.add(y,y)
  +b = Nat.mul(2n,x)
  +c = Nat.mul(6n,y)
  +r = Nat.add(x,Nat.add(x,Nat.mul(8n,y)))
  %Equal.sym(Nat,Nat.mul(2n,Nat.add(x,z)),Nat.add(b,Nat.mul(2n,z)),P.add_right(2n,x,z)) :
    {Nat.add(a,_) == r : Nat}
  %A.assoc(2n,3n,y) : {Nat.add(a,Nat.add(b,_)) == r : Nat}
  %P.assoc(x,x,Nat.mul(8n,y)) : {Nat.add(a,Nat.add(b,c)) == _ : Nat}
  %P.zero(x) : {Nat.add(a,Nat.add(b,c)) == Nat.add(Nat.add(x,_),Nat.mul(8n,y)) : Nat}
  %P.assoc(y,y,c) : {Nat.add(a,Nat.add(b,c)) == Nat.add(b,_) : Nat}
  P.swap(a,b,c)

def balance(+x: Nat,+y: Nat) ->
  M.Le(Nat.add(Nat.add(y,y),Nat.mul(2n,w(x,y,1n,3n))),Nat.add(x,Nat.add(Nat.mul(2n,w(x,y,0n,0n)),w(x,y,1n,8n)))):
  +a = Nat.add(y,y)
  +b = Nat.add(x,Nat.mul(3n,y))
  +c = Nat.add(x,Nat.mul(8n,y))
  +t = Nat.add(a,Nat.mul(2n,b))
  %Equal.sym(Nat,w(x,y,1n,3n),b,row(x,y,3n)) :
    M.Le(Nat.add(a,Nat.mul(2n,_)),Nat.add(x,Nat.add(Nat.mul(2n,w(x,y,0n,0n)),w(x,y,1n,8n))))
  %Equal.sym(Nat,w(x,y,0n,0n),0n,none(x,y)) : M.Le(t,Nat.add(x,Nat.add(Nat.mul(2n,_),w(x,y,1n,8n))))
  %Equal.sym(Nat,w(x,y,1n,8n),c,row(x,y,8n)) : M.Le(t,Nat.add(x,_))
  %algebra(x,y) : M.Le(t,_)
  M.same(t)

def paid(+i: Nat) -> Chain.Paid(i,2n,T.whole(),N.scale(1n,T.whole()),2n,3n,3n):
  +x = L.reading(i,2n)
  +y = L.reading(i,3n)
  +u = Nat.add(y,y)
  +v = Nat.mul(2n,w(x,y,1n,3n))
  +t = Nat.add(Nat.mul(2n,w(x,y,0n,0n)),w(x,y,1n,8n))
  %P.add_right(2n,u,v) : M.Le(_,Nat.add(Nat.mul(2n,x),Nat.mul(2n,t)))
  %P.add_right(2n,x,t) : M.Le(Nat.mul(2n,Nat.add(u,v)),_)
  A.left(2n,Nat.add(u,v),Nat.add(x,t),balance(x,y))

# The largest product of step factors is 4. Its square-norm
# allowance from the profile is 3*3/2, at every precision.
def pure(+i: Nat,+h: Nat,digit: M.Le(L.unit(i),h)) ->
  K.Projected(i,2n,T.whole(),N.scale(1n,T.whole()),h,0n,0n,L.reading(i,4n)):
  Chain.pure(i,2n,T.whole(),N.scale(1n,T.whole()),h,4n,2n,3n,3n,
    Chain.ratio(i,4n,2n,3n,3n,h,{==},{==},{==},{==},{==},digit),paid(i))

def raw() -> K.Projected(3n,2n,T.whole(),N.scale(1n,T.whole()),9n,30n,0n,L.reading(3n,12n)):
  Chain.combine(3n,2n,T.whole(),N.scale(1n,T.whole()),9n,30n,4n,2n,12n,{==},{==},{==},
    Sample.span(),{==},pure(3n,9n,{==}))

def pre() -> K.Projected(3n,2n,T.whole(),N.scale(1n,T.whole()),9n,30n,0n,L.reading(3n,6n)):
  Chain.tighten(3n,2n,T.whole(),N.scale(1n,T.whole()),9n,30n,6n,12n,{==},{==},raw())
