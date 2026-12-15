import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/log_order.bend as Order
import ../math/product_log.bend as L
import ../math/products.bend as A
import ../math/rational.bend as Q
import ./height.bend as V
import ./normalize.bend as N
import ./orbit_height.bend as H
import ./short_cost.bend as K

# A comparison of positive integers bounds the log of a pure branch.
# The strict upper power endpoints cost at most one measured digit.
def ratio(+i: Nat,+x: Nat,+z: Nat,+a: Nat,+b: Nat,+h: Nat,
          px: M.Le(1n,x),pz: M.Le(1n,z),pa: M.Le(1n,a),pb: M.Le(1n,b),
          fit: M.Le(Nat.mul(x,z),Nat.mul(a,b)),digit: M.Le(L.unit(i),h)) ->
  M.Le(Nat.add(L.reading(i,x),L.reading(i,z)),Nat.add(h,Nat.add(L.reading(i,a),L.reading(i,b)))):
  +s = Nat.add(L.reading(i,x),L.reading(i,z))
  +t = Nat.add(L.reading(i,a),L.reading(i,b))
  +u = L.reading(i,Nat.mul(x,z))
  +v = L.reading(i,Nat.mul(a,b))
  M.twice(Nat.is_le(1n,x),px,M.Le(s,Nat.add(h,t)),xx => xp =>
    M.twice(Nat.is_le(1n,z),pz,M.Le(s,Nat.add(h,t)),zz => zp =>
      M.trans(s,v,Nat.add(h,t),
        M.trans(s,u,v,Order.bottom(i,x,z,xx,zz),
          Order.mono(i,Nat.mul(x,z),Nat.mul(a,b),M.product(1n,x,1n,z,xp,zp),fit)),
        M.trans(v,Nat.add(L.unit(i),t),Nat.add(h,t),
          %P.assoc(L.unit(i),L.reading(i,a),L.reading(i,b)) : M.Le(v,_)
          Order.product(i,a,b,pa,pb),
          M.sum(L.unit(i),h,t,t,digit,M.same(t))))))

def debit(i: Nat,d: Nat,xs: N.Plan,q: Q.Q) -> Nat: Nat.mul(2n,Nat.mul(d,N.minus(i,xs,q)))
def credit(+i: Nat,d: Nat,+xs: N.Plan,q: Q.Q) -> Nat:
  Nat.mul(2n,Nat.add(Nat.mul(d,N.plus(i,xs,q)),N.gain(i,xs)))

# If a smaller positive cap is certified on the signed sums, it
# fits the very same price before projection.
def tighten(+i: Nat,+d: Nat,+xs: N.Plan,+q: Q.Q,+h: Nat,+b: Nat,+v: Nat,+u: Nat,
            pos: M.Le(1n,v),le: M.Le(v,u),paid: K.Projected(i,d,xs,q,h,b,0n,L.reading(i,u))) ->
  K.Projected(i,d,xs,q,h,b,0n,L.reading(i,v)):
  +a = debit(i,d,xs,q)
  +x = Nat.mul(d,L.reading(i,v))
  +y = Nat.mul(d,L.reading(i,u))
  +r = Nat.add(Nat.mul(d,K.base(h,b,0n)),credit(i,d,xs,q))
  M.trans(Nat.add(x,a),Nat.add(y,a),r,
    M.sum(x,y,a,a,A.left(d,L.reading(i,v),L.reading(i,u),Order.mono(i,v,u,pos,le)),M.same(a)),paid)

def Paid(+i: Nat,+d: Nat,+xs: N.Plan,+q: Q.Q,z: Nat,a: Nat,b: Nat) -> Type:
  M.Le(Nat.add(Nat.mul(d,Nat.add(L.reading(i,a),L.reading(i,b))),debit(i,d,xs,q)),
       Nat.add(Nat.mul(d,L.reading(i,z)),credit(i,d,xs,q)))

def pure(+i: Nat,+d: Nat,+xs: N.Plan,+q: Q.Q,+h: Nat,+x: Nat,+z: Nat,+a: Nat,+b: Nat,
         local: M.Le(Nat.add(L.reading(i,x),L.reading(i,z)),Nat.add(h,Nat.add(L.reading(i,a),L.reading(i,b)))),
         paid: Paid(i,d,xs,q,z,a,b)) ->
  K.Projected(i,d,xs,q,h,0n,0n,L.reading(i,x)):
  +v = L.reading(i,x)
  +t = L.reading(i,z)
  +p = Nat.add(L.reading(i,a),L.reading(i,b))
  V.cancel(Nat.mul(d,v),Nat.mul(d,h),Nat.mul(d,t),Nat.mul(d,p),debit(i,d,xs,q),credit(i,d,xs,q),
    %P.add_right(d,v,t) : M.Le(_,Nat.add(Nat.mul(d,h),Nat.mul(d,p)))
    %P.add_right(d,h,p) : M.Le(Nat.mul(d,Nat.add(v,t)),_)
    A.left(d,Nat.add(v,t),Nat.add(h,p),local),paid)

# u bounds the weighted second moment times the mass. The sum of
# the absolute coefficients, repeated over all branches, is at most m.
def combine(+i: Nat,+d: Nat,+xs: N.Plan,+q: Q.Q,+h: Nat,+b: Nat,+x: Nat,+m: Nat,+u: Nat,
            px: M.Le(1n,x),mass: M.Le(1n,Nat.mul(m,m)),out: M.Le(1n,u),
            span: M.Le(u,Nat.mul(Nat.mul(m,m),x)),
            count: M.Le(Order.price(i,Nat.mul(m,m)),Nat.mul(2n,b)),
            single: K.Projected(i,d,xs,q,h,0n,0n,L.reading(i,x))) ->
  K.Projected(i,d,xs,q,h,b,0n,L.reading(i,u)):
  +s = Nat.mul(m,m)
  +r = L.reading(i,u)
  +p = L.reading(i,x)
  +t = L.reading(i,Nat.mul(s,x))
  +l = Nat.mul(2n,b)
  H.add(d,p,r,l,h,debit(i,d,xs,q),credit(i,d,xs,q),single,
    M.trans(r,t,Nat.add(l,p),Order.mono(i,u,Nat.mul(s,x),out,span),
      M.trans(t,Nat.add(Order.price(i,s),p),Nat.add(l,p),Order.product(i,s,x,mass,px),
        M.sum(Order.price(i,s),l,p,p,count,M.same(p)))))
