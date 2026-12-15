import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/isqrt.bend as I
import ../math/products.bend as A
import ../volume/gains.bend as G
import ./selection_cost.bend as C

# The two appearances of a signed volume must be the same.
def settle(+yp: Nat,+ym: Nat,+a: Nat,+b: Nat,+c: Nat,
           f: M.Le(yp,Nat.add(ym,a)),
           r: M.Le(Nat.add(ym,b),Nat.add(yp,c))) ->
  M.Le(b,Nat.add(a,c)):
  I.cancel(ym,b,Nat.add(a,c),
    M.trans(Nat.add(ym,b),Nat.add(yp,c),Nat.add(ym,Nat.add(a,c)),r,
      %P.assoc(ym,a,c) : M.Le(Nat.add(yp,c),_)
      M.sum(yp,Nat.add(ym,a),c,c,f,M.same(c))))

# For the same n selected rows, g = h+K is nonnegative, x = K+extra,
# and Y = log(squared-volume ratio) + d*K. R = rp-rm.
def Heights(+d: Nat,n: Nat,s: Nat,l: Nat,x: Nat,delta: Nat,
            +g: Nat,+yp: Nat,+ym: Nat,rp: Nat,rm: Nat) -> Type:
  (M.Le(yp,Nat.add(ym,Nat.add(Nat.mul(n,g),C.cost(s,x,delta)))) &
   M.Le(Nat.add(ym,Nat.mul(d,Nat.add(g,rp))),
        Nat.add(yp,Nat.mul(d,Nat.add(rm,Nat.mul(3n,l))))))

def clear(+d: Nat,+a: Nat,+b: Nat,+c: Nat,+t: Nat,pos: M.Le(1n,d),
          h: M.Le(Nat.mul(d,Nat.add(a,b)),Nat.add(Nat.mul(d,a),Nat.add(Nat.mul(d,c),Nat.mul(d,t))))) ->
  M.Le(b,Nat.add(c,t)):
  +u = Nat.mul(d,a)
  +v = Nat.mul(d,b)
  +w = Nat.mul(d,Nat.add(c,t))
  G.factor(b,Nat.add(c,t),d,pos,
    %A.flip(d,b) : M.Le(_,Nat.mul(Nat.add(c,t),d))
    %A.flip(d,Nat.add(c,t)) : M.Le(v,_)
    I.cancel(u,v,w,
      %P.add_right(d,a,b) : M.Le(_,Nat.add(u,w))
      %Equal.sym(Nat,w,Nat.add(Nat.mul(d,c),Nat.mul(d,t)),P.add_right(d,c,t)) :
        M.Le(Nat.mul(d,Nat.add(a,b)),Nat.add(u,_))
      h))

def ceiling(q: Nat,c: Nat) -> Nat: Nat.add(C.rate(q,c),3n)

def pay(+d: Nat,+l: Nat,+k: Nat,+rm: Nat,+a: Nat,
        h: M.Le(a,Nat.mul(d,Nat.mul(k,l)))) ->
  M.Le(Nat.add(a,Nat.mul(d,Nat.add(rm,Nat.mul(3n,l)))),
       Nat.add(Nat.mul(d,rm),Nat.mul(d,Nat.mul(Nat.add(k,3n),l)))):
  +x = Nat.mul(d,rm)
  +y = Nat.mul(d,Nat.mul(3n,l))
  +z = Nat.mul(d,Nat.mul(Nat.add(k,3n),l))
  %Equal.sym(Nat,Nat.mul(d,Nat.add(rm,Nat.mul(3n,l))),Nat.add(x,y),
    P.add_right(d,rm,Nat.mul(3n,l))) : M.Le(Nat.add(a,_),Nat.add(x,z))
  %P.swap(x,a,y) : M.Le(_,Nat.add(x,z))
  M.sum(x,x,Nat.add(a,y),z,M.same(x),A.pool(d,l,k,3n,a,y,h,M.same(y)))

# 3bf9ddd:nc/nt/grh/star.n, star_residual with signed readings.
def bound(+d: Nat,+n: Nat,+s: Nat,+l: Nat,+x: Nat,+delta: Nat,+g: Nat,
          +yp: Nat,+ym: Nat,+rp: Nat,+rm: Nat,+q: Nat,+c: Nat,
          pos: M.Le(1n,d),dim: {Nat.add(n,s) == d : Nat},
          heights: Heights(d,n,s,l,x,delta,g,yp,ym,rp,rm),
          paid: M.Le(C.cost(s,x,delta),Nat.mul(d,Nat.mul(C.rate(q,c),l)))) ->
  M.Le(rp,Nat.add(rm,Nat.mul(ceiling(q,c),l))):
  (f,r) = heights
  +a = Nat.mul(n,g)
  +b = C.cost(s,x,delta)
  +v = Nat.mul(d,Nat.add(g,rp))
  +u = Nat.mul(d,Nat.add(rm,Nat.mul(3n,l)))
  +w = Nat.mul(d,g)
  +y = Nat.mul(ceiling(q,c),l)
  +z = Nat.add(Nat.mul(d,rm),Nat.mul(d,y))
  clear(d,g,rp,rm,y,pos,
    M.trans(v,Nat.add(Nat.add(a,b),u),Nat.add(w,z),
      settle(yp,ym,Nat.add(a,b),v,u,f,r),
      %Equal.sym(Nat,Nat.add(Nat.add(a,b),u),Nat.add(a,Nat.add(b,u)),P.assoc(a,b,u)) :
        M.Le(_,Nat.add(w,z))
      M.sum(a,w,Nat.add(b,u),z,
        A.right(n,d,g,%dim : M.Le(n,_) M.append(n,s)),
        pay(d,l,C.rate(q,c),rm,b,paid))))
