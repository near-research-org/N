import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/copowers.bend as C
import ../math/isqrt.bend as I
import ../math/products.bend as A
import ../math/product_log.bend as L
import ../math/rational.bend as Q
import ../volume/gains.bend as G
import ./places.bend as Z
import ./height.bend as V
import ./normalize.bend as N

# The allowance on a mixed determinant is charged at the same site
# that paid the local loss. z counts the selected columns.
def Fits(+i: Nat,+d: Nat,xs: N.Plan,rows: V.Rows,+z: Nat) -> Type:
  match xs rows:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case N.At{r,a,_} <> tail x <> rest:
      (M.Le(Nat.mul(d,Z.fee(x)),Nat.mul(z,Nat.mul(L.reading(i,2n+r),a))) &
       Fits(i,d,tail,rest,z))
    case _ _: {False{} == True{} : Bool}

def Index(+i: Nat,d: Nat,xs: N.Plan,rows: V.Rows,z: Nat) -> Type:
  M.Le(Nat.mul(d,Z.delta(rows)),Nat.mul(z,N.loss(i,xs)))

def local(+i: Nat,+d: Nat,+xs: N.Plan,+rows: V.Rows,+z: Nat,h: Fits(i,d,xs,rows,z)) ->
  Index(i,d,xs,rows,z):
  match xs rows:
    case Nil{} Nil{}:
      %Equal.sym(Nat,Nat.mul(d,0n),0n,A.zero(d)) : M.Le(_,Nat.mul(z,0n))
      M.zero(Nat.mul(z,0n))
    case Nil{} +x <> +rest: M.impossible(Index(i,d,[],x <> rest,z),h)
    case N.At{+r,+a,+b} <> +tail Nil{}:
      M.impossible(Index(i,d,N.At{r,a,b} <> tail,[],z),h)
    case N.At{+r,+a,_} <> +tail +x <> +rest:
      (one,later) = h
      +f = Z.fee(x)
      +s = Z.delta(rest)
      +u = Nat.mul(L.reading(i,2n+r),a)
      +v = N.loss(i,tail)
      %Equal.sym(Nat,Nat.mul(d,Nat.add(f,s)),Nat.add(Nat.mul(d,f),Nat.mul(d,s)),P.add_right(d,f,s)) :
        M.Le(_,Nat.mul(z,Nat.add(u,v)))
      %Equal.sym(Nat,Nat.mul(z,Nat.add(u,v)),Nat.add(Nat.mul(z,u),Nat.mul(z,v)),P.add_right(z,u,v)) :
        M.Le(Nat.add(Nat.mul(d,f),Nat.mul(d,s)),_)
      M.sum(Nat.mul(d,f),Nat.mul(z,u),Nat.mul(d,s),Nat.mul(z,v),one,local(i,d,tail,rest,z,later))

def clear(+t: Nat,+x: Nat,+y: Nat,h: M.Le(Nat.mul(1n+t,x),Nat.mul(1n+t,y))) -> M.Le(x,y):
  G.factor(x,y,1n+t,M.zero(t),
    %A.flip(1n+t,x) : M.Le(_,Nat.mul(y,1n+t))
    %A.flip(1n+t,y) : M.Le(Nat.mul(1n+t,x),_) h)

def index(+i: Nat,+t: Nat,+xs: N.Plan,+rows: V.Rows,+z: Nat,+b: Nat,
          fees: Fits(i,1n+t,xs,rows,z),budget: M.Le(N.loss(i,xs),Nat.mul(1n+t,b))) ->
  M.Le(Z.delta(rows),Nat.mul(z,b)):
  +d = Nat.add(1n,t)
  +v = N.loss(i,xs)
  clear(t,Z.delta(rows),Nat.mul(z,b),
    %A.swap(z,d,b) : M.Le(Nat.mul(d,Z.delta(rows)),_)
    M.trans(Nat.mul(d,Z.delta(rows)),Nat.mul(z,v),Nat.mul(z,Nat.mul(d,b)),
      local(i,d,xs,rows,z,fees),A.left(z,v,Nat.mul(d,b),budget)))

# h is the height before projection with the common shift K included.
# p pays for projection and b occurs once in the input norm and once
# more in the local estimate. The signed log of q may be negative.
def base(h: Nat,b: Nat,p: Nat) -> Nat: Nat.add(Nat.mul(2n,b),Nat.add(p,h))
def Projected(+i: Nat,+d: Nat,+xs: N.Plan,+q: Q.Q,h: Nat,b: Nat,p: Nat,y: Nat) -> Type:
  M.Le(Nat.add(Nat.mul(d,y),Nat.mul(2n,Nat.mul(d,N.minus(i,xs,q)))),
       Nat.add(Nat.mul(d,base(h,b,p)),Nat.mul(2n,Nat.add(Nat.mul(d,N.plus(i,xs,q)),N.gain(i,xs)))))

def twice(+u: Nat,+v: Nat,+a: Nat,+b: Nat,
          h: M.Le(Nat.add(u,a),Nat.add(v,b))) ->
  M.Le(Nat.add(Nat.mul(2n,Nat.add(u,a)),0n),Nat.add(Nat.mul(2n,v),Nat.mul(2n,b))):
  %Equal.sym(Nat,Nat.add(Nat.mul(2n,Nat.add(u,a)),0n),Nat.mul(2n,Nat.add(u,a)),P.zero(Nat.mul(2n,Nat.add(u,a)))) :
    M.Le(_,Nat.add(Nat.mul(2n,v),Nat.mul(2n,b)))
  %P.add_right(2n,v,b) : M.Le(Nat.mul(2n,Nat.add(u,a)),_)
  A.left(2n,Nat.add(u,a),Nat.add(v,b),h)

def remove(+t: Nat,+x: Nat,+y: Nat,+b: Nat,+u: Nat,+v: Nat,+a: Nat,
           measured: M.Le(Nat.add(Nat.mul(1n+t,y),Nat.mul(2n,v)),
                         Nat.add(Nat.mul(1n+t,x),Nat.mul(2n,Nat.add(u,a)))),
           price: M.Le(Nat.add(u,a),Nat.add(v,Nat.mul(1n+t,b)))) ->
  M.Le(y,Nat.add(Nat.mul(2n,b),x)):
  +d = Nat.add(1n,t)
  +l = Nat.mul(d,y)
  +r = Nat.mul(d,x)
  +s = Nat.mul(d,b)
  +e = Nat.mul(2n,b)
  clear(t,y,Nat.add(e,x),
    %Equal.sym(Nat,Nat.mul(d,Nat.add(e,x)),Nat.add(Nat.mul(d,e),r),P.add_right(d,e,x)) :
      M.Le(l,_)
    %P.comm(r,Nat.mul(d,e)) : M.Le(l,_)
    %A.swap(2n,d,b) : M.Le(l,Nat.add(r,_))
    %P.zero(l) : M.Le(_,Nat.add(r,Nat.mul(2n,s)))
    V.cancel(l,r,Nat.mul(2n,v),Nat.mul(2n,Nat.add(u,a)),0n,Nat.mul(2n,s),measured,twice(u,v,a,s,price)))

def allow(+h: Nat,+b: Nat,+p: Nat,+l: Nat,+g: Nat,jet: M.Le(Nat.add(h,l),Nat.add(g,b)),
          reserve: M.Le(Nat.add(Nat.mul(5n,b),p),l)) ->
  M.Le(Nat.add(Nat.mul(2n,b),base(h,b,p)),g):
  +u = Nat.mul(2n,b)
  +x = Nat.mul(5n,b)
  +v = Nat.add(p,h)
  +z = Nat.add(h,l)
  I.cancel(b,Nat.add(u,Nat.add(u,v)),g,
    %P.assoc(u,u,v) : M.Le(Nat.add(b,_),Nat.add(b,g))
    %M.distribute(2n,2n,b) : M.Le(Nat.add(b,Nat.add(_,v)),Nat.add(b,g))
    %P.assoc(b,Nat.mul(4n,b),v) : M.Le(_,Nat.add(b,g))
    %P.assoc(x,p,h) : M.Le(_,Nat.add(b,g))
    %P.comm(h,Nat.add(x,p)) : M.Le(_,Nat.add(b,g))
    %P.comm(g,b) : M.Le(Nat.add(h,Nat.add(x,p)),_)
    M.trans(Nat.add(h,Nat.add(x,p)),z,Nat.add(g,b),M.sum(h,h,Nat.add(x,p),l,M.same(h),reserve),jet))

def row(+i: Nat,+t: Nat,+xs: N.Plan,+q: Q.Q,+h: Nat,+b: Nat,+p: Nat,+l: Nat,+y: Nat,+g: Nat,
        floor: N.Floor(i,xs,1n+t,q),budget: M.Le(N.loss(i,xs),Nat.mul(1n+t,b)),
        measured: Projected(i,1n+t,xs,q,h,b,p,y),
        jet: M.Le(Nat.add(h,l),Nat.add(g,b)),reserve: M.Le(Nat.add(Nat.mul(5n,b),p),l)) ->
  M.Le(y,g):
  +u = Nat.mul(1n+t,N.plus(i,xs,q))
  +v = Nat.mul(1n+t,N.minus(i,xs,q))
  +a = N.gain(i,xs)
  +s = N.loss(i,xs)
  +w = Nat.mul(1n+t,b)
  +c = base(h,b,p)
  M.trans(y,Nat.add(Nat.mul(2n,b),c),g,
    remove(t,c,y,b,u,v,a,measured,
      M.trans(Nat.add(u,a),Nat.add(v,s),Nat.add(v,w),floor,
        M.sum(v,v,s,w,M.same(v),budget))),
    allow(h,b,p,l,g,jet,reserve))

# The same local losses and one copy of their budget pay for both
# the row bound y <= g and the index bound delta <= z B.
def Short(+i: Nat,+t: Nat,+xs: N.Plan,rows: V.Rows,z: Nat,+b: Nat,+l: Nat,+g: Nat,y: Nat) -> Type:
  &h:Nat -> &p:Nat ->
    ((C.Pairwise(N.bases(xs)) & Fits(i,1n+t,xs,rows,z)) &
     (M.Le(N.loss(i,xs),Nat.mul(1n+t,b)) &
      (Projected(i,1n+t,xs,N.scale(t,xs),h,b,p,y) &
       (M.Le(Nat.add(h,l),Nat.add(g,b)) & M.Le(Nat.add(Nat.mul(5n,b),p),l)))))

def both(+i: Nat,+t: Nat,+xs: N.Plan,+rows: V.Rows,+z: Nat,+b: Nat,+l: Nat,+g: Nat,+y: Nat,
         proof: Short(i,t,xs,rows,z,b,l,g,y)) ->
  (M.Le(y,g) & M.Le(Z.delta(rows),Nat.mul(z,b))):
  (+h,data) = proof
  (+p,checks) = data
  (first,other) = checks
  (primes,fees) = first
  (budget,rest) = other
  (local_norm,more) = rest
  (jet,reserve) = more
  M.twice(Nat.is_le(N.loss(i,xs),Nat.mul(1n+t,b)),budget,
    (M.Le(y,g) & M.Le(Z.delta(rows),Nat.mul(z,b))),a => d =>
      (row(i,t,xs,N.scale(t,xs),h,b,p,l,y,g,N.floor(i,t,xs,primes),a,local_norm,jet,reserve),
       index(i,t,xs,rows,z,b,fees,d)))

def certify(+i: Nat,+t: Nat,+xs: N.Plan,+rows: V.Rows,+z: Nat,+b: Nat,+l: Nat,+g: Nat,+y: Nat,
            +h: Nat,+p: Nat,primes: C.Pairwise(N.bases(xs)),fees: Fits(i,1n+t,xs,rows,z),
            budget: M.Le(N.loss(i,xs),Nat.mul(1n+t,b)),
            measured: Projected(i,1n+t,xs,N.scale(t,xs),h,b,p,y),
            jet: M.Le(Nat.add(h,l),Nat.add(g,b)),reserve: M.Le(Nat.add(Nat.mul(5n,b),p),l)) ->
  Short(i,t,xs,rows,z,b,l,g,y):
  (h,p,((primes,fees),(budget,(measured,(jet,reserve)))))
