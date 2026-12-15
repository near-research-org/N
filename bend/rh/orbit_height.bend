import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/log_order.bend as Order
import ../math/product_log.bend as L
import ../math/products.bend as A
import ../math/rational.bend as Q
import ../volume/orbit_norm.bend as O
import ./normalize.bend as N
import ./short_cost.bend as K

# Separate the size of the columns before projection from the group
# and class costs. x and y are log readings in the same units.
def add(+d: Nat,+x: Nat,+y: Nat,+p: Nat,+z: Nat,+a: Nat,+b: Nat,
        before: M.Le(Nat.add(Nat.mul(d,x),a),Nat.add(Nat.mul(d,z),b)),
        increase: M.Le(y,Nat.add(p,x))) ->
  M.Le(Nat.add(Nat.mul(d,y),a),Nat.add(Nat.mul(d,Nat.add(p,z)),b)):
  +u = Nat.mul(d,p)
  +v = Nat.mul(d,x)
  +w = Nat.mul(d,z)
  +l = Nat.add(Nat.mul(d,y),a)
  +r = Nat.add(Nat.add(u,w),b)
  %Equal.sym(Nat,Nat.mul(d,Nat.add(p,z)),Nat.add(u,w),P.add_right(d,p,z)) :
    M.Le(l,Nat.add(_,b))
  M.trans(l,Nat.add(Nat.add(u,v),a),r,
    M.sum(Nat.mul(d,y),Nat.add(u,v),a,a,
      %P.add_right(d,p,x) : M.Le(Nat.mul(d,y),_)
      A.left(d,y,Nat.add(p,x),increase),M.same(a)),
    %Equal.sym(Nat,Nat.add(Nat.add(u,v),a),Nat.add(u,Nat.add(v,a)),P.assoc(u,v,a)) : M.Le(_,r)
    %Equal.sym(Nat,r,Nat.add(u,Nat.add(w,b)),P.assoc(u,w,b)) : M.Le(Nat.add(u,Nat.add(v,a)),_)
    M.sum(u,u,Nat.add(v,a),Nat.add(w,b),M.same(u),before))

def price(i: Nat,c: Nat,g: Nat) -> Nat: Order.price(i,O.allowance(c,g))
def measure(i: Nat,rows: O.Family) -> Nat: L.reading(i,O.peak(rows))

def growth(+i: Nat,+c: Nat,+g: Nat,+u: Nat,+rows: O.Family,
           pos: M.Le(1n,O.allowance(c,g)),nonzero: M.Le(1n,u),projection: O.Checked(c,g,u,rows)) ->
  M.Le(measure(i,rows),Nat.add(price(i,c,g),L.reading(i,u))):
  +n = O.allowance(c,g)
  +t = Nat.mul(n,u)
  M.twice(Nat.is_le(1n,n),pos,M.Le(measure(i,rows),Nat.add(price(i,c,g),L.reading(i,u))),a => b =>
    M.twice(Nat.is_le(1n,u),nonzero,M.Le(measure(i,rows),Nat.add(price(i,c,g),L.reading(i,u))),x => y =>
      M.trans(measure(i,rows),L.reading(i,t),Nat.add(price(i,c,g),L.reading(i,u)),
        Order.mono(i,O.peak(rows),t,O.nonzero(rows),
          O.bound(c,g,u,rows,M.product(1n,n,1n,u,a,x),projection)),
        Order.product(i,n,u,b,y))))


# Return the growth bound on the actual reading as well as the
# budget used in the endgame. D is a common squared denominator.
def remaining(+i: Nat,c: Nat,g: Nat,d: Nat) -> Nat: Nat.sub(price(i,c,g),L.reading(i,d))
def cover(+x: Nat,+y: Nat) -> M.Le(x,Nat.add(y,Nat.sub(x,y))):
  match x y:
    case 0n _: M.zero(Nat.add(y,Nat.sub(0n,y)))
    case 1n+k 0n: M.same(1n+k)
    case 1n+k 1n+j: cover(k,j)

def rescale(+m: Nat,+u: Nat,+p: Nat,+v: Nat,h: M.Le(m,Nat.add(p,u))) ->
  M.Le(m,Nat.add(v,Nat.add(Nat.sub(p,v),u))):
  %P.assoc(v,Nat.sub(p,v),u) : M.Le(m,_)
  M.trans(m,Nat.add(p,u),Nat.add(Nat.add(v,Nat.sub(p,v)),u),h,
    M.sum(p,Nat.add(v,Nat.sub(p,v)),u,u,cover(p,v),M.same(u)))

def Verified(+i: Nat,d: Nat,xs: N.Plan,q: Q.Q,h: Nat,b: Nat,
           rows: O.Family,den: Nat,p: Nat,+y: Nat) -> Type:
  (M.Le(measure(i,rows),Nat.add(L.reading(i,den),y)) & K.Projected(i,d,xs,q,h,b,p,y))

def project(+i: Nat,+d: Nat,+xs: N.Plan,+q: Q.Q,+h: Nat,+b: Nat,
            +c: Nat,+g: Nat,+u: Nat,+rows: O.Family,+den: Nat,
            pos: M.Le(1n,O.allowance(c,g)),nonzero: M.Le(1n,u),valid: M.Le(1n,den),
            projection: O.Checked(c,g,u,rows),pre: K.Projected(i,d,xs,q,h,b,0n,L.reading(i,u))) ->
  Verified(i,d,xs,q,h,b,rows,den,remaining(i,c,g,den),Nat.add(remaining(i,c,g,den),L.reading(i,u))):
  +a = Nat.mul(2n,Nat.mul(d,N.minus(i,xs,q)))
  +e = Nat.mul(2n,Nat.add(Nat.mul(d,N.plus(i,xs,q)),N.gain(i,xs)))
  +p = remaining(i,c,g,den)
  +y = Nat.add(p,L.reading(i,u))
  (rescale(measure(i,rows),L.reading(i,u),price(i,c,g),L.reading(i,den),
     growth(i,c,g,u,rows,pos,nonzero,projection)),
   %P.swap(p,Nat.mul(2n,b),h) : M.Le(Nat.add(Nat.mul(d,y),a),Nat.add(Nat.mul(d,_),e))
   add(d,L.reading(i,u),y,p,K.base(h,b,0n),a,e,pre,M.same(y)))
