import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/peak.bend as Peak
import ../adder/proof.bend as P
import ../math/cyclic.bend as C
import ../math/pairing.bend as V
import ../math/positive.bend as N
import ../math/power_log.bend as L
import ../math/products.bend as A
import ../math/units.bend as U
import ../math/weyl_word.bend as Y
import ./phase_energy.bend as E
import ./phase_layout.bend as K
import ./phase_lower.bend as Z
import ./phase_moment.bend as H
import ./phase_polar.bend as R
import ./weyl_field.bend as G
import ./weyl_matrix.bend as F

# c counts the squares of the signed sums at individual positions.
# e is the energy of the phase differences, x the coefficient norm.
def Bound(+m: Nat,+e: Nat,+x: Nat,+c: Nat) -> Type:
  (M.Le(R.twice(x),e) & {Nat.add(e,R.twice(c)) == R.twice(Nat.mul(m,x)) : Nat})
def combine(+m: Nat,+a: Nat,+x: Nat,+c: Nat,+b: Nat,+y: Nat,+d: Nat,
            h: Bound(m,a,x,c),k: Bound(m,b,y,d)) ->
  Bound(m,Nat.add(a,b),Nat.add(x,y),Nat.add(c,d)):
  (i,j) = h
  (u,v) = k
  +l = Nat.add(Nat.add(a,b),R.twice(Nat.add(c,d)))
  +s = Nat.mul(m,x)
  +t = Nat.mul(m,y)
  (%P.interchange(x,x,y,y) : M.Le(_,Nat.add(a,b))
   M.sum(R.twice(x),a,R.twice(y),b,i,u),
   %Equal.sym(Nat,Nat.mul(m,Nat.add(x,y)),Nat.add(s,t),P.add_right(m,x,y)) : {l == R.twice(_) : Nat}
   %P.interchange(s,s,t,t) : {l == _ : Nat}
   %j : {l == Nat.add(_,R.twice(t)) : Nat}
   %v : {l == Nat.add(Nat.add(a,R.twice(c)),_) : Nat}
   %P.interchange(c,c,d,d) : {Nat.add(Nat.add(a,b),_) == Nat.add(Nat.add(a,R.twice(c)),Nat.add(b,R.twice(d))) : Nat}
   P.interchange(a,b,R.twice(c),R.twice(d)))

def credit(+p: B.Bits,+v: G.Field,d: Nat,n: Nat,+xs: V.Vec) -> Nat:
  match d:
    case 0n: H.mass(p,G.block(p,v,xs))
    case 1n++r:
      match n:
        case 0n: 0n
        case 1n++k:
          Nat.add(credit(p,v,r,N.value(p),C.red(p,k) <> xs),credit(p,v,1n+r,k,xs))
def total(+p: B.Bits,+v: G.Field,+d: Nat,+n: Nat,+xs: V.Vec) ->
  Bound(N.value(p),G.total(p,v,d,n,xs),K.total(p,v,d,n,xs),credit(p,v,d,n,xs)):
  match d:
    case 0n:
      +s = G.block(p,v,xs)
      (Z.lower(p,v,xs),
       %Z.zero(p,v,xs) :
         {Nat.add(E.energy(p,s),R.twice(H.mass(p,s))) == R.twice(Nat.mul(N.value(p),Nat.add(_,K.norm(p,s,B.value(p))))) : Nat}
       H.exact(p,s))
    case 1n++r:
      match n:
        case 0n:
          ({==},%Equal.sym(Nat,Nat.mul(N.value(p),0n),0n,A.zero(N.value(p))) : {0n == R.twice(_) : Nat}
           {==})
        case 1n++k:
          +m = N.value(p)
          +ys: V.Vec = C.red(p,k) <> xs
          combine(m,G.total(p,v,r,m,ys),K.total(p,v,r,m,ys),credit(p,v,r,m,ys),
                    G.total(p,v,1n+r,k,xs),K.total(p,v,1n+r,k,xs),credit(p,v,1n+r,k,xs),
                    total(p,v,r,m,ys),total(p,v,1n+r,k,xs))

def halve(+a: Nat,+b: Nat,h: M.Le(R.twice(a),R.twice(b))) -> M.Le(a,b):
  L.unscale(a,b,
    %P.twice(a) : M.Le(_,Nat.double(b))
    %P.twice(b) : M.Le(R.twice(a),_)
    h)

def price(m: Nat,x: Nat,c: Nat) -> Nat: Nat.sub(Nat.mul(m,x),c)
def covered(+e: Nat,+c: Nat,+y: Nat,j: {Nat.add(e,R.twice(c)) == R.twice(y) : Nat}) -> M.Le(c,y):
  halve(c,y,
    %j : M.Le(R.twice(c),_)
    M.widen(R.twice(c),R.twice(c),e,M.same(R.twice(c))))

# Subtraction is exact, even for the two-rail representation of zero.
def exact(+m: Nat,+e: Nat,+x: Nat,+c: Nat,h: Bound(m,e,x,c)) ->
  {R.twice(price(m,x,c)) == e : Nat}:
  (_,+j) = h
  +y = Nat.mul(m,x)
  +b = price(m,x,c)
  +u = R.twice(c)
  U.cancel(u,R.twice(b),e,
    %P.comm(e,u) : {Nat.add(u,R.twice(b)) == _ : Nat}
    %Equal.sym(Nat,Nat.add(e,u),R.twice(y),j) : {Nat.add(u,R.twice(b)) == _ : Nat}
    %Peak.restore(c,y,covered(e,c,y,j)) : {Nat.add(u,R.twice(b)) == R.twice(_) : Nat}
    P.interchange(c,c,b,b))

def norm(+p: B.Bits,d: Nat,v: G.Field) -> Nat: K.total(p,v,d,N.value(p),[])
def savings(+p: B.Bits,d: Nat,v: G.Field) -> Nat: credit(p,v,d,N.value(p),[])
def cost(+p: B.Bits,+d: Nat,+v: G.Field) -> Nat: price(N.value(p),norm(p,d,v),savings(p,d,v))

def doubled(+p: B.Bits,+d: Nat,+v: G.Field) ->
  {R.twice(cost(p,d,v)) == G.energy(p,d,v) : Nat}:
  exact(N.value(p),G.energy(p,d,v),norm(p,d,v),savings(p,d,v),total(p,v,d,N.value(p),[]))
def lower(+p: B.Bits,+d: Nat,+v: G.Field,
          h: Bound(N.value(p),G.energy(p,d,v),norm(p,d,v),savings(p,d,v))) ->
  M.Le(R.twice(norm(p,d,v)),G.energy(p,d,v)):
  (low,_) = h
  low

def transfer(+p: B.Bits,+d: Nat,+v: G.Field,+w: G.Field,h: {G.energy(p,d,w) == G.energy(p,d,v) : Nat}) ->
  M.Le(norm(p,d,w),cost(p,d,v)):
  halve(norm(p,d,w),cost(p,d,v),
    %Equal.sym(Nat,R.twice(cost(p,d,v)),G.energy(p,d,v),doubled(p,d,v)) : M.Le(R.twice(norm(p,d,w)),_)
    %h : M.Le(R.twice(norm(p,d,w)),_)
    lower(p,d,w,total(p,w,d,N.value(p),[])))

def word(+p: B.Bits,+ms: Y.Moves,+v: G.Field) ->
  M.Le(norm(p,F.rank(Y.collect(ms)),G.apply(ms,v)),cost(p,F.rank(Y.collect(ms)),v)):
  transfer(p,F.rank(Y.collect(ms)),v,G.apply(ms,v),G.exact(p,ms,v))
