import Base
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ./positive.bend as N
import ./products.bend as A
import ./range.bend as R
import ./power_laws.bend as W
import ./power_log.bend as E
import ./product_log.bend as L

def powers(+m: Nat,+x: Nat,+y: Nat,h: M.Le(x,y)) ->
  M.Le(N.repeat(x,m),N.repeat(y,m)):
  match m:
    case 0n: {==}
    case 1n+k:
      M.twice(Nat.is_le(x,y),h,M.Le(N.repeat(x,1n+k),N.repeat(y,1n+k)),a => b =>
        M.product(x,y,N.repeat(x,k),N.repeat(y,k),a,powers(k,x,y,b)))

# The lower dyadic endpoint for x lies strictly below the upper one for y.
def endpoints(+m: Nat,+x: Nat,+y: Nat,+a: Nat,+b: Nat,
              left: E.Inside(x,m,a),right: E.Inside(y,m,b),h: M.Le(x,y)) -> M.Le(a,b):
  (low,_) = left
  (_,high) = right
  W.reflect(a,1n+b,M.trans(1n+R.pow(a),1n+N.repeat(y,m),R.pow(1n+b),
    M.trans(R.pow(a),N.repeat(x,m),N.repeat(y,m),low,powers(m,x,y,h)),high))

def samples(+m: Nat,+x: Nat,+y: Nat,pos: M.Le(1n,x),h: M.Le(x,y)) ->
  M.Le(E.sample(x,m),E.sample(y,m)):
  +a = E.sample(x,m)
  +b = E.sample(y,m)
  M.twice(Nat.is_le(1n,x),pos,M.Le(a,b),p => q =>
    M.twice(Nat.is_le(x,y),h,M.Le(a,b),l => r =>
      endpoints(m,x,y,a,b,E.bracket(x,m,p),E.bracket(y,m,M.trans(1n,x,y,q,l)),r)))

def mono(+i: Nat,+x: Nat,+y: Nat,pos: M.Le(1n,x),h: M.Le(x,y)) ->
  M.Le(L.reading(i,x),L.reading(i,y)):
  A.left(L.unit(i),E.sample(x,1n+i),E.sample(y,1n+i),samples(1n+i,x,y,pos,h))

# Two strict upper endpoints lose only one binary digit together.
def strict(+x: Nat,+y: Nat,+a: Nat,+b: Nat,h: M.Le(1n+x,a),j: M.Le(1n+y,b)) ->
  M.Le(1n+Nat.mul(x,y),Nat.mul(a,b)):
  +z = Nat.mul(x,y)
  M.trans(1n+z,Nat.mul(1n+x,1n+y),Nat.mul(a,b),
    %Equal.sym(Nat,Nat.mul(x,1n+y),Nat.add(x,z),P.mul_succ(x,y)) : M.Le(z,Nat.add(y,_))
    M.widen(z,Nat.add(x,z),y,M.widen(z,z,x,M.same(z))),
    M.product(1n+x,a,1n+y,b,h,j))

def compose(+m: Nat,+x: Nat,+y: Nat,+a: Nat,+b: Nat,+s: Nat,
            left: E.Inside(x,m,a),right: E.Inside(y,m,b),both: E.Inside(Nat.mul(x,y),m,s)) ->
  M.Le(s,Nat.add(1n+a,b)):
  (_,u) = left
  (_,v) = right
  (low,_) = both
  +p = N.repeat(x,m)
  +q = N.repeat(y,m)
  +t = Nat.add(1n+a,b)
  W.reflect(s,1n+t,
    %P.succ(a,b) : M.Le(1n+R.pow(s),R.pow(1n+_))
    %Equal.sym(Nat,R.pow(Nat.add(1n+a,1n+b)),Nat.mul(R.pow(1n+a),R.pow(1n+b)),W.dyadic(1n+a,1n+b)) :
      M.Le(1n+R.pow(s),_)
    M.trans(1n+R.pow(s),1n+Nat.mul(p,q),Nat.mul(R.pow(1n+a),R.pow(1n+b)),
      %W.product(x,y,m) : M.Le(R.pow(s),_) low,
      strict(p,q,R.pow(1n+a),R.pow(1n+b),u,v)))

def price(+i: Nat,x: Nat) -> Nat: Nat.add(L.unit(i),L.reading(i,x))

def product(+i: Nat,+x: Nat,+y: Nat,h: M.Le(1n,x),j: M.Le(1n,y)) ->
  M.Le(L.reading(i,Nat.mul(x,y)),Nat.add(price(i,x),L.reading(i,y))):
  +m = Nat.add(1n,i)
  +a = E.sample(x,m)
  +b = E.sample(y,m)
  +s = E.sample(Nat.mul(x,y),m)
  +u = L.unit(i)
  %P.mul_succ(u,a) : M.Le(Nat.mul(u,s),Nat.add(_,Nat.mul(u,b)))
  %P.add_right(u,1n+a,b) : M.Le(Nat.mul(u,s),_)
  A.left(u,s,Nat.add(1n+a,b),
    M.twice(Nat.is_le(1n,x),h,M.Le(s,Nat.add(1n+a,b)),l => p =>
      M.twice(Nat.is_le(1n,y),j,M.Le(s,Nat.add(1n+a,b)),r => q =>
        compose(m,x,y,a,b,s,E.bracket(x,m,l),E.bracket(y,m,r),
          E.bracket(Nat.mul(x,y),m,M.product(1n,x,1n,y,p,q))))))

# The extra digit in compose can be necessary.
def extra() -> {E.sample(5n,2n) == 4n : Nat}: {==}
def carry() -> {E.sample(25n,2n) == 9n : Nat}: {==}

# In the other direction the lower endpoints multiply exactly.
def floor_product(+m: Nat,+x: Nat,+y: Nat,
                  h: M.Le(1n,x),j: M.Le(1n,y),pos: M.Le(1n,Nat.mul(x,y))) ->
  E.Within(Nat.add(E.sample(x,m),E.sample(y,m)),E.sample(Nat.mul(x,y),m),
           Nat.add(1n+E.sample(x,m),1n+E.sample(y,m))):
  +a = E.sample(x,m)
  +b = E.sample(y,m)
  E.read(Nat.mul(x,y),m,Nat.add(a,b),Nat.add(1n+a,1n+b),pos,
    E.join(x,y,m,a,1n+a,b,1n+b,E.measured(x,m,h),E.measured(y,m,j)))

def lower(+a: Nat,+b: Nat,c: Nat,h: E.Within(a,b,c)) -> M.Le(a,b):
  (lo,_) = h
  lo

def bottom(+i: Nat,+x: Nat,+y: Nat,h: M.Le(1n,x),j: M.Le(1n,y)) ->
  M.Le(Nat.add(L.reading(i,x),L.reading(i,y)),L.reading(i,Nat.mul(x,y))):
  +m = Nat.add(1n,i)
  +a = E.sample(x,m)
  +b = E.sample(y,m)
  +s = E.sample(Nat.mul(x,y),m)
  %P.add_right(L.unit(i),a,b) : M.Le(_,L.reading(i,Nat.mul(x,y)))
  A.left(L.unit(i),Nat.add(a,b),s,
    M.twice(Nat.is_le(1n,x),h,M.Le(Nat.add(a,b),s),l => p =>
      M.twice(Nat.is_le(1n,y),j,M.Le(Nat.add(a,b),s),r => q =>
        lower(Nat.add(a,b),s,Nat.add(1n+a,1n+b),
          floor_product(m,x,y,l,r,M.product(1n,x,1n,y,p,q))))))
